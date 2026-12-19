import Mathlib

open scoped BigOperators

namespace KlausenLattice

/-- Centered integer interval of radius r. -/
def centeredInterval (r : ℤ) : Finset ℤ := Finset.Icc (-r) r

theorem mem_centeredInterval (r z : ℤ) : z ∈ centeredInterval r ↔ |z| ≤ r := by
  rw [centeredInterval, Finset.mem_Icc, abs_le]

/-- The gain contribution of the jump operators in the original coordinates. -/
noncomputable def jumpGain (g : ℝ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (ρ : ℤ × ℤ → ℂ) (x y : ℤ) : ℂ :=
  (g : ℂ) * (∑' k : ℤ, ∑' u : ℤ, ∑' v : ℤ, ℓ k x u * ρ (u, v) * star (ℓ k y v))

/-- Gain coefficient for a first-coordinate displacement d, output relative
coordinate m and input relative coordinate n. -/
noncomputable def jumpGainCoefficient (r : ℕ) (g : ℝ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (d m n : ℤ) : ℂ :=
  (g : ℂ) * ∑ q ∈ centeredInterval r, ℓ q 0 d * star (ℓ q m (d + n))

private theorem jump_translate (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hℓ : ∀ k a b, ℓ (k+1) (a+1) (b+1) = ℓ k a b)
    (k a b x : ℤ) : ℓ (x+k) (x+a) (x+b) = ℓ k a b := by
  have hp : Function.Periodic (fun z : ℤ => ℓ (k+z) (a+z) (b+z)) 1 := by
    intro z
    simpa only [add_assoc] using hℓ (k+z) (a+z) (b+z)
  simpa only [Int.cast_id, mul_one, add_zero, add_comm x] using hp.int_mul_eq x

private theorem tsum_translate (x : ℤ) (f g : ℤ → ℂ) (h : ∀ z, f (x + z) = g z) :
    (∑' z : ℤ, f z) = ∑' z : ℤ, g z :=
  ((Equiv.addLeft x).tsum_eq f).symm.trans (tsum_congr h)

private theorem product_eq_zero (r : ℕ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hRange : ∀ k a b, (r : ℤ) < max |a-k| |b-k| → ℓ k a b = 0)
    (q d m n : ℤ)
    (hout : (r : ℤ) < |q| ∨ (2 * (r : ℤ)) < |d| ∨
      (2 * (r : ℤ)) < |m| ∨ (2 * (r : ℤ)) < |n|) :
    ℓ q 0 d * star (ℓ q m (d+n)) = 0 := by
  by_contra hne
  have ha : ℓ q 0 d ≠ 0 := fun hz => hne (by simp [hz])
  have hb : ℓ q m (d+n) ≠ 0 := fun hz => hne (by simp [hz])
  have ha' : max |(0 : ℤ)-q| |d-q| ≤ (r : ℤ) :=
    le_of_not_gt (fun h => ha (hRange q 0 d h))
  have hb' : max |m-q| |d+n-q| ≤ (r : ℤ) :=
    le_of_not_gt (fun h => hb (hRange q m (d+n) h))
  obtain ⟨hq, hdq⟩ := max_le_iff.mp ha'
  obtain ⟨hmq, hnq⟩ := max_le_iff.mp hb'
  have hq' : |q| ≤ (r : ℤ) := by simpa using hq
  have hd' : |d| ≤ 2 * (r : ℤ) := by
    have h := abs_sub_le d q 0
    simp only [sub_zero] at h
    omega
  have hm' : |m| ≤ 2 * (r : ℤ) := by
    have h := abs_sub_le m q 0
    simp only [sub_zero] at h
    omega
  have hn' : |n| ≤ 2 * (r : ℤ) := by
    have h := abs_sub_le (d+n) q d
    rw [show d+n-d = n by omega, abs_sub_comm q d] at h
    omega
  omega

/-- Only the listed bounded displacements can carry a nonzero gain coefficient. -/
theorem jumpGainCoefficient_eq_zero (r : ℕ) (g : ℝ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hRange : ∀ k a b, (r : ℤ) < max |a-k| |b-k| → ℓ k a b = 0)
    (d m n : ℤ)
    (hout : (2 * (r : ℤ)) < |d| ∨ (2 * (r : ℤ)) < |m| ∨ (2 * (r : ℤ)) < |n|) :
    jumpGainCoefficient r g ℓ d m n = 0 := by
  unfold jumpGainCoefficient
  have hs : (∑ q ∈ centeredInterval r, ℓ q 0 d * star (ℓ q m (d+n))) = 0 :=
    Finset.sum_eq_zero fun q _ => product_eq_zero r ℓ hRange q d m n (Or.inr hout)
  rw [hs, mul_zero]

/-- Exact finite form of the gain in coordinates (x, x+m).
The coefficients are independent of x. -/
theorem jumpGain_centered (r : ℕ) (g : ℝ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hRange : ∀ k a b, (r : ℤ) < max |a-k| |b-k| → ℓ k a b = 0)
    (hℓ : ∀ k a b, ℓ (k+1) (a+1) (b+1) = ℓ k a b)
    (ρ : ℤ × ℤ → ℂ) (x m : ℤ) :
    jumpGain g ℓ ρ x (x+m) =
      ∑ d ∈ centeredInterval (2 * (r : ℤ)), ∑ n ∈ centeredInterval (2 * (r : ℤ)),
        jumpGainCoefficient r g ℓ d m n * ρ (x+d, x+d+n) := by
  let F (q d n : ℤ) := (ℓ q 0 d * star (ℓ q m (d+n))) * ρ (x+d, x+d+n)
  have htranslate :
      (∑' k : ℤ, ∑' u : ℤ, ∑' v : ℤ, ℓ k x u * ρ (u,v) * star (ℓ k (x+m) v)) =
      ∑' q : ℤ, ∑' d : ℤ, ∑' n : ℤ, F q d n := by
    apply tsum_translate x
    intro q
    apply tsum_translate x
    intro d
    apply tsum_translate (x+d)
    intro n
    have h1 := jump_translate ℓ hℓ q 0 d x
    have h2 := jump_translate ℓ hℓ q m (d+n) x
    rw [add_zero] at h1
    rw [← add_assoc] at h2
    rw [h1, h2]
    exact mul_right_comm _ _ _
  have hzero (q d n : ℤ)
      (hout : (r : ℤ) < |q| ∨ (2 * (r : ℤ)) < |d| ∨
        (2 * (r : ℤ)) < |m| ∨ (2 * (r : ℤ)) < |n|) : F q d n = 0 := by
    simp only [F, product_eq_zero r ℓ hRange q d m n hout, zero_mul]
  let T := centeredInterval (2 * (r : ℤ))
  let S := centeredInterval (r : ℤ)
  have hn (q d : ℤ) : (∑' n : ℤ, F q d n) = ∑ n ∈ T, F q d n := by
    apply tsum_eq_sum
    intro n hn
    have h := lt_of_not_ge (fun hn' => hn ((mem_centeredInterval _ _).mpr hn'))
    exact hzero q d n (Or.inr (Or.inr (Or.inr h)))
  have hd (q : ℤ) : (∑' d : ℤ, ∑ n ∈ T, F q d n) = ∑ d ∈ T, ∑ n ∈ T, F q d n := by
    apply tsum_eq_sum
    intro d hd
    have h := lt_of_not_ge (fun hd' => hd ((mem_centeredInterval _ _).mpr hd'))
    exact Finset.sum_eq_zero fun n _ => hzero q d n (Or.inr (Or.inl h))
  have hq : (∑' q : ℤ, ∑ d ∈ T, ∑ n ∈ T, F q d n) = ∑ q ∈ S, ∑ d ∈ T, ∑ n ∈ T, F q d n := by
    apply tsum_eq_sum
    intro q hq
    have h := lt_of_not_ge (fun hq' => hq ((mem_centeredInterval _ _).mpr hq'))
    exact Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun n _ => hzero q d n (Or.inl h)
  unfold jumpGain
  rw [htranslate]
  simp_rw [hn, hd]
  rw [hq, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := S) (t := T), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.mul_sum]
  rw [show (∑ q ∈ S, F q d n) =
    (∑ q ∈ S, ℓ q 0 d * star (ℓ q m (d+n))) * ρ (x+d,x+d+n) by
    simp only [F, Finset.sum_mul]]
  exact (mul_assoc _ _ _).symm

/-- The gain is zero outside the output strip. -/
theorem jumpGain_eq_zero_of_relative_gt (r : ℕ) (g : ℝ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hRange : ∀ k a b, (r : ℤ) < max |a-k| |b-k| → ℓ k a b = 0)
    (hℓ : ∀ k a b, ℓ (k+1) (a+1) (b+1) = ℓ k a b)
    (ρ : ℤ × ℤ → ℂ) (x m : ℤ) (hm : 2 * (r : ℤ) < |m|) :
    jumpGain g ℓ ρ x (x+m) = 0 := by
  rw [jumpGain_centered r g ℓ hRange hℓ ρ x m]
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro n _
  rw [jumpGainCoefficient_eq_zero r g ℓ hRange d m n (Or.inr (Or.inl hm)), zero_mul]

end KlausenLattice
