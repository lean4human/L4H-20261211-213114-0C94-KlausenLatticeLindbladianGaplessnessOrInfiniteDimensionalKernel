import Mathlib

open scoped BigOperators

namespace KlausenLattice

/-- Relative displacements in a band of radius `r`. -/
def laurentOffsets (r : ℕ) : Finset ℤ := Finset.Icc (-(r : ℤ)) r

private theorem abs_outside_window (r : ℕ) (c z : ℤ)
    (hz : z ∉ Finset.Icc (c - (r : ℤ)) (c + (r : ℤ))) : (r : ℤ) < |z - c| := by
  simp only [Finset.mem_Icc] at hz
  rw [lt_abs]
  omega

private theorem tsum_in_window (r : ℕ) (c : ℤ) (f : ℤ → ℂ)
    (hf : ∀ z, (r : ℤ) < |z - c| → f z = 0) :
    (∑' z, f z) = ∑ z ∈ Finset.Icc (c - (r : ℤ)) (c + (r : ℤ)), f z :=
  tsum_eq_sum fun z hz => hf z (abs_outside_window r c z hz)

/-- A translation invariant matrix kernel depends on its displacement only. -/
theorem kernel_eq_displacement {a : ℤ → ℤ → ℂ}
    (ha : ∀ x y, a (x + 1) (y + 1) = a x y) (x y : ℤ) :
    a x y = a 0 (y - x) := by
  have hp : Function.Periodic (fun z : ℤ => a z (y - x + z)) 1 := fun z => by
    simpa only [add_assoc] using ha z (y - x + z)
  simpa only [mul_one, Int.cast_id, sub_add_cancel, add_zero] using hp.int_mul_eq x

/-- The Gram kernel of the jump at a single center. -/
noncomputable def localJumpGram (ℓ : ℤ → ℤ → ℤ → ℂ) (k a b : ℤ) : ℂ :=
  ∑' w : ℤ, star (ℓ k w a) * ℓ k w b

/-- The coefficient matrix of the sum of the jump Gram operators. -/
noncomputable def jumpGramKernel (ℓ : ℤ → ℤ → ℤ → ℂ) (a b : ℤ) : ℂ :=
  ∑' k : ℤ, localJumpGram ℓ k a b

private theorem localJumpGram_zero_left {r : ℕ} {ℓ : ℤ → ℤ → ℤ → ℂ}
    (hℓ : ∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0)
    (k a b : ℤ) (ha : (r : ℤ) < |a - k|) : localJumpGram ℓ k a b = 0 := by
  simp [localJumpGram, hℓ k _ a (ha.trans_le (le_max_right _ _))]

private theorem localJumpGram_zero_right {r : ℕ} {ℓ : ℤ → ℤ → ℤ → ℂ}
    (hℓ : ∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0)
    (k a b : ℤ) (hb : (r : ℤ) < |b - k|) : localJumpGram ℓ k a b = 0 := by
  simp [localJumpGram, hℓ k _ b (hb.trans_le (le_max_right _ _))]

private theorem localJumpGram_band {r : ℕ} {ℓ : ℤ → ℤ → ℤ → ℂ}
    (hℓ : ∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0)
    (k a b : ℤ) (hab : (2 * r : ℕ) < |a - b|) : localJumpGram ℓ k a b = 0 := by
  by_cases ha : (r : ℤ) < |a - k|
  · exact localJumpGram_zero_left hℓ k a b ha
  by_cases hb : (r : ℤ) < |b - k|
  · exact localJumpGram_zero_right hℓ k a b hb
  have ha' := abs_le.mp (le_of_not_gt ha)
  have hb' := abs_le.mp (le_of_not_gt hb)
  exfalso
  push_cast at hab
  rw [lt_abs] at hab
  omega

theorem jumpGramKernel_band {r : ℕ} {ℓ : ℤ → ℤ → ℤ → ℂ}
    (hℓ : ∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0)
    (a b : ℤ) (hab : (2 * r : ℕ) < |a - b|) : jumpGramKernel ℓ a b = 0 := by
  simp [jumpGramKernel, localJumpGram_band hℓ _ a b hab]

theorem jumpGramKernel_shift {ℓ : ℤ → ℤ → ℤ → ℂ}
    (hℓ : ∀ k x y, ℓ (k + 1) (x + 1) (y + 1) = ℓ k x y) (a b : ℤ) :
    jumpGramKernel ℓ (a + 1) (b + 1) = jumpGramKernel ℓ a b := by
  unfold jumpGramKernel
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun k => localJumpGram ℓ k (a + 1) (b + 1))]
  apply tsum_congr
  intro k
  unfold localJumpGram
  change (∑' w : ℤ, star (ℓ (k + 1) w (a + 1)) * ℓ (k + 1) w (b + 1)) = _
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun w => star (ℓ (k + 1) w (a + 1)) * ℓ (k + 1) w (b + 1))]
  apply tsum_congr
  intro w
  change star (ℓ (k + 1) (w + 1) (a + 1)) * ℓ (k + 1) (w + 1) (b + 1) = _
  simp only [hℓ]

/-- The effective Hamiltonian kernel, with the dissipative Gram term included. -/
noncomputable def effectiveKernel (g : ℝ) (h : ℤ → ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℤ → ℂ) (a b : ℤ) : ℂ :=
  h a b - (Complex.I * (g : ℂ) / 2) * jumpGramKernel ℓ a b

/-- The Laurent coefficient at signed column minus row displacement `s`. -/
noncomputable def laurentCoefficient (g : ℝ) (h : ℤ → ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℤ → ℂ) (s : ℤ) : ℂ := effectiveKernel g h ℓ 0 s

theorem effectiveKernel_eq_displacement (g : ℝ) (h : ℤ → ℤ → ℂ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hh : ∀ x y, h (x + 1) (y + 1) = h x y)
    (hℓ : ∀ k x y, ℓ (k + 1) (x + 1) (y + 1) = ℓ k x y) (a b : ℤ) :
    effectiveKernel g h ℓ a b = laurentCoefficient g h ℓ (b - a) := by
  apply kernel_eq_displacement
  intro x y
  simp only [effectiveKernel, hh, jumpGramKernel_shift hℓ]

theorem effectiveKernel_band {r : ℕ} (g : ℝ) (h : ℤ → ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hh : ∀ x y, (r : ℤ) < |x - y| → h x y = 0)
    (hℓ : ∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0)
    (a b : ℤ) (hab : (2 * r : ℕ) < |a - b|) : effectiveKernel g h ℓ a b = 0 := by
  have hr : (r : ℤ) < |a - b| := by
    push_cast at hab
    omega
  simp [effectiveKernel, hh a b hr, jumpGramKernel_band hℓ a b hab]

/-- A fixed finite reindexing turns the left convolution into signed displacements. -/
private theorem tsum_offset (r : ℕ) (c : ℤ) (f : ℤ → ℂ)
    (hf : ∀ z, (r : ℤ) < |z - c| → f z = 0) :
    (∑' z, f z) = ∑ s ∈ laurentOffsets r, f (c + s) := by
  calc
    (∑' z : ℤ, f z) = ∑' s : ℤ, f (s + c) := ((Equiv.addRight c).tsum_eq f).symm
    _ = ∑ s ∈ laurentOffsets r, f (s + c) := tsum_eq_sum fun s hs => by
      apply hf
      rw [add_sub_cancel_right]
      have hout : s ∉ Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ)) := by
        simpa only [laurentOffsets, zero_sub, zero_add] using hs
      simpa only [sub_zero] using abs_outside_window r 0 s hout
    _ = _ := Finset.sum_congr rfl fun s _ => by rw [add_comm s c]

/-- Left multiplication by a banded, translation-invariant kernel. -/
theorem laurent_left_finite_shifts (d : ℕ) (a : ℤ → ℤ → ℂ)
    (ha : ∀ x y, a (x + 1) (y + 1) = a x y)
    (hband : ∀ x y, (d : ℤ) < |x - y| → a x y = 0)
    (f : ℤ × ℤ → ℂ) (x m : ℤ) :
    (∑' z : ℤ, a x z * f (z, x + m - z)) =
      ∑ s ∈ laurentOffsets d, a 0 s * f (x + s, m - s) := by
  rw [tsum_offset d x _ (fun z hz => by rw [hband x z (by rwa [abs_sub_comm]), zero_mul])]
  apply Finset.sum_congr rfl
  intro s _
  rw [kernel_eq_displacement ha]
  have h₁ : x + s - x = s := by omega
  have h₂ : x + m - (x + s) = m - s := by omega
  rw [h₁, h₂]

/-- Right multiplication by the adjoint of a banded, translation-invariant kernel. -/
theorem laurent_right_adjoint_finite_shifts (d : ℕ) (a : ℤ → ℤ → ℂ)
    (ha : ∀ x y, a (x + 1) (y + 1) = a x y)
    (hband : ∀ x y, (d : ℤ) < |x - y| → a x y = 0)
    (f : ℤ × ℤ → ℂ) (x m : ℤ) :
    (∑' z : ℤ, f (x, z - x) * star (a (x + m) z)) =
      ∑ s ∈ laurentOffsets d, f (x, m + s) * star (a 0 s) := by
  rw [tsum_offset d (x + m) _ (fun z hz => by
    rw [hband (x + m) z (by rwa [abs_sub_comm]), star_zero, mul_zero])]
  apply Finset.sum_congr rfl
  intro s _
  rw [kernel_eq_displacement ha]
  have h₁ : x + m + s - (x + m) = s := by omega
  have h₂ : x + m + s - x = m + s := by omega
  rw [h₁, h₂]


private theorem localJumpGram_star (ℓ : ℤ → ℤ → ℤ → ℂ) (k a b : ℤ) :
    star (localJumpGram ℓ k a b) = localJumpGram ℓ k b a := by
  simp only [localJumpGram, tsum_star, star_mul, star_star]

theorem jumpGramKernel_star (ℓ : ℤ → ℤ → ℤ → ℂ) (a b : ℤ) :
    star (jumpGramKernel ℓ a b) = jumpGramKernel ℓ b a := by
  simp only [jumpGramKernel, tsum_star, localJumpGram_star]

private theorem tsum_tsum_comm_of_rectangle (s t : Finset ℤ) (f : ℤ → ℤ → ℂ)
    (hs : ∀ k z, k ∉ s → f k z = 0) (ht : ∀ k z, z ∉ t → f k z = 0) :
    (∑' k, ∑' z, f k z) = ∑' z, ∑' k, f k z := by
  have h₁ : (∑' k, ∑' z, f k z) = ∑ k ∈ s, ∑ z ∈ t, f k z := by
    rw [tsum_eq_sum (s := s) fun k hk => by simp only [hs k _ hk, tsum_zero]]
    exact Finset.sum_congr rfl fun k _ => tsum_eq_sum (ht k)
  have h₂ : (∑' z, ∑' k, f k z) = ∑ z ∈ t, ∑ k ∈ s, f k z := by
    rw [tsum_eq_sum (s := t) fun z hz => by simp only [ht _ z hz, tsum_zero]]
    exact Finset.sum_congr rfl fun z _ => tsum_eq_sum fun k hk => hs k z hk
  rw [h₁, h₂, Finset.sum_comm]

/-- Collapse the left anticommutator into the same banded Gram kernel. -/
theorem left_anticommutator_eq_gram {r : ℕ} {ℓ : ℤ → ℤ → ℤ → ℂ}
    (hℓ : ∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0)
    (ρ : ℤ × ℤ → ℂ) (x y : ℤ) :
    (∑' k, ∑' z, localJumpGram ℓ k x z * ρ (z, y)) =
      ∑' z, jumpGramKernel ℓ x z * ρ (z, y) := by
  rw [tsum_tsum_comm_of_rectangle (Finset.Icc (x - (r : ℤ)) (x + (r : ℤ)))
    (Finset.Icc (x - ((2 * r : ℕ) : ℤ)) (x + ((2 * r : ℕ) : ℤ))) _
    (fun k z hk => by
      rw [localJumpGram_zero_left hℓ k x z (by
        rw [abs_sub_comm]
        exact abs_outside_window r x k hk), zero_mul])
    (fun k z hz => by
      rw [localJumpGram_band hℓ k x z (by
        rw [abs_sub_comm]
        exact abs_outside_window (2 * r) x z hz), zero_mul])]
  simp only [jumpGramKernel, tsum_mul_right]

/-- Collapse the right anticommutator into the same banded Gram kernel. -/
theorem right_anticommutator_eq_gram {r : ℕ} {ℓ : ℤ → ℤ → ℤ → ℂ}
    (hℓ : ∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0)
    (ρ : ℤ × ℤ → ℂ) (x y : ℤ) :
    (∑' k, ∑' z, ρ (x, z) * localJumpGram ℓ k z y) =
      ∑' z, ρ (x, z) * jumpGramKernel ℓ z y := by
  rw [tsum_tsum_comm_of_rectangle (Finset.Icc (y - (r : ℤ)) (y + (r : ℤ)))
    (Finset.Icc (y - ((2 * r : ℕ) : ℤ)) (y + ((2 * r : ℕ) : ℤ))) _
    (fun k z hk => by
      rw [localJumpGram_zero_right hℓ k z y (by
        rw [abs_sub_comm]
        exact abs_outside_window r y k hk), mul_zero])
    (fun k z hz => by
      rw [localJumpGram_band hℓ k z y (abs_outside_window (2 * r) y z hz), mul_zero])]
  simp only [jumpGramKernel, tsum_mul_left]


private theorem star_effectiveKernel (g : ℝ) (h : ℤ → ℤ → ℂ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hHerm : ∀ x y, h x y = star (h y x)) (x y : ℤ) :
    star (effectiveKernel g h ℓ y x) =
      h x y + (Complex.I * (g : ℂ) / 2) * jumpGramKernel ℓ x y := by
  have hc : star (Complex.I * (g : ℂ) / 2) = -(Complex.I * (g : ℂ) / 2) := by
    simp [Complex.conj_I, neg_div]
  rw [effectiveKernel, star_sub, star_mul, hc, jumpGramKernel_star, ← hHerm x y]
  ring

/-- The finite convolution in translation and relative coordinates, including both
anticommutators. The right-hand term is the adjoint of the effective kernel. -/
theorem nonJump_finite_shifts (r : ℕ) (g : ℝ) (h : ℤ → ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hHerm : ∀ x y, h x y = star (h y x))
    (hhBand : ∀ x y, (r : ℤ) < |x - y| → h x y = 0)
    (hℓBand : ∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0)
    (hhShift : ∀ x y, h (x + 1) (y + 1) = h x y)
    (hℓShift : ∀ k x y, ℓ (k + 1) (x + 1) (y + 1) = ℓ k x y)
    (f : ℤ × ℤ → ℂ) (x m : ℤ) :
    -Complex.I * ((∑' z : ℤ, h x z * f (z, x + m - z)) -
      (∑' z : ℤ, f (x, z - x) * h z (x + m))) -
      (g : ℂ) / 2 * ((∑' k : ℤ, ∑' z : ℤ, localJumpGram ℓ k x z * f (z, x + m - z)) +
        (∑' k : ℤ, ∑' z : ℤ, f (x, z - x) * localJumpGram ℓ k z (x + m))) =
      -Complex.I * (∑ s ∈ laurentOffsets (2 * r), laurentCoefficient g h ℓ s * f (x + s, m - s)) +
      Complex.I * (∑ s ∈ laurentOffsets (2 * r), f (x, m + s) * star (laurentCoefficient g h ℓ s)) := by
  let y := x + m
  let ρ : ℤ × ℤ → ℂ := fun p => f (p.1, p.2 - p.1)
  have hLeft := left_anticommutator_eq_gram hℓBand ρ x y
  have hRight := right_anticommutator_eq_gram hℓBand ρ x y
  change (∑' k : ℤ, ∑' z : ℤ, localJumpGram ℓ k x z * f (z, x + m - z)) =
    (∑' z : ℤ, jumpGramKernel ℓ x z * f (z, x + m - z)) at hLeft
  change (∑' k : ℤ, ∑' z : ℤ, f (x, z - x) * localJumpGram ℓ k z (x + m)) =
    (∑' z : ℤ, f (x, z - x) * jumpGramKernel ℓ z (x + m)) at hRight
  rw [hLeft, hRight]
  have hShift (a b : ℤ) : effectiveKernel g h ℓ (a + 1) (b + 1) = effectiveKernel g h ℓ a b := by
    simp only [effectiveKernel, hhShift, jumpGramKernel_shift hℓShift]
  have hBand (a b : ℤ) (hab : (2 * r : ℕ) < |a - b|) : effectiveKernel g h ℓ a b = 0 :=
    effectiveKernel_band g h ℓ hhBand hℓBand a b hab
  simp only [laurentCoefficient]
  rw [← laurent_left_finite_shifts (2 * r) _ hShift hBand f x m,
    ← laurent_right_adjoint_finite_shifts (2 * r) _ hShift hBand f x m]
  simp only [star_effectiveKernel g h ℓ hHerm]
  simp only [effectiveKernel, sub_mul, mul_add, mul_assoc]
  have hLh : Summable (fun z : ℤ => h x z * f (z, x + m - z)) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (x - (r : ℤ)) (x + (r : ℤ)))
    intro z hz
    rw [hhBand x z (by rw [abs_sub_comm]; exact abs_outside_window r x z hz), zero_mul]
  have hRh : Summable (fun z : ℤ => f (x, z - x) * h z (x + m)) := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (y - (r : ℤ)) (y + (r : ℤ)))
    intro z hz
    rw [hhBand z y (abs_outside_window r y z hz), mul_zero]
  have hLg : Summable (fun z : ℤ => (Complex.I * (g : ℂ) / 2) *
      (jumpGramKernel ℓ x z * f (z, x + m - z))) := by
    apply summable_of_ne_finset_zero
      (s := Finset.Icc (x - ((2 * r : ℕ) : ℤ)) (x + ((2 * r : ℕ) : ℤ)))
    intro z hz
    rw [jumpGramKernel_band hℓBand x z (by
      rw [abs_sub_comm]
      exact abs_outside_window (2 * r) x z hz), zero_mul, mul_zero]
  have hRg : Summable (fun z : ℤ => (Complex.I * (g : ℂ) / 2) *
      (f (x, z - x) * jumpGramKernel ℓ z (x + m))) := by
    apply summable_of_ne_finset_zero
      (s := Finset.Icc (y - ((2 * r : ℕ) : ℤ)) (y + ((2 * r : ℕ) : ℤ)))
    intro z hz
    rw [jumpGramKernel_band hℓBand z y (abs_outside_window (2 * r) y z hz), mul_zero, mul_zero]
  rw [hLh.tsum_sub hLg]
  have hright :
      (∑' z : ℤ, (f (x, z - x) * h z (x + m) +
        f (x, z - x) * ((Complex.I * (g : ℂ) / 2) * jumpGramKernel ℓ z (x + m)))) =
      (∑' z : ℤ, f (x, z - x) * h z (x + m)) +
        ∑' z : ℤ, (Complex.I * (g : ℂ) / 2) *
          (f (x, z - x) * jumpGramKernel ℓ z (x + m)) := by
    rw [← hRh.tsum_add hRg]
    exact tsum_congr fun z => by ring
  rw [hright]
  simp only [tsum_mul_left]
  ring_nf
  simp only [Complex.I_sq, neg_one_mul]
  ring


/-- Exact entry formula in centered coordinates. The last term is the original
jump gain, ready to use with its independent finite-offset representation. -/
theorem lindbladEntry_finite_shifts (r : ℕ) (g : ℝ) (h : ℤ → ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hHerm : ∀ x y, h x y = star (h y x))
    (hhBand : ∀ x y, (r : ℤ) < |x - y| → h x y = 0)
    (hℓBand : ∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0)
    (hhShift : ∀ x y, h (x + 1) (y + 1) = h x y)
    (hℓShift : ∀ k x y, ℓ (k + 1) (x + 1) (y + 1) = ℓ k x y)
    (f : ℤ × ℤ → ℂ) (x m : ℤ) :
    -Complex.I * ((∑' z : ℤ, h x z * f (z, x + m - z)) -
      (∑' z : ℤ, f (x, z - x) * h z (x + m))) +
      (g : ℂ) * (∑' k : ℤ,
        ((∑' u : ℤ, ∑' v : ℤ, ℓ k x u * f (u, v - u) * star (ℓ k (x + m) v)) -
          (1 / 2 : ℂ) * (∑' z : ℤ, localJumpGram ℓ k x z * f (z, x + m - z)) -
          (1 / 2 : ℂ) * (∑' z : ℤ, f (x, z - x) * localJumpGram ℓ k z (x + m)))) =
      -Complex.I * (∑ s ∈ laurentOffsets (2 * r), laurentCoefficient g h ℓ s * f (x + s, m - s)) +
      Complex.I * (∑ s ∈ laurentOffsets (2 * r), f (x, m + s) * star (laurentCoefficient g h ℓ s)) +
      (g : ℂ) * (∑' k : ℤ, ∑' u : ℤ, ∑' v : ℤ,
        ℓ k x u * f (u, v - u) * star (ℓ k (x + m) v)) := by
  let y := x + m
  let gain (k : ℤ) := ∑' u : ℤ, ∑' v : ℤ, ℓ k x u * f (u, v - u) * star (ℓ k y v)
  let left (k : ℤ) := ∑' z : ℤ, localJumpGram ℓ k x z * f (z, y - z)
  let right (k : ℤ) := ∑' z : ℤ, f (x, z - x) * localJumpGram ℓ k z y
  have hGain : Summable gain := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (x - (r : ℤ)) (x + (r : ℤ)))
    intro k hk
    have hx : (r : ℤ) < |x - k| := by
      rw [abs_sub_comm]
      exact abs_outside_window r x k hk
    simp [gain, hℓBand k x _ (hx.trans_le (le_max_left _ _))]
  have hLeft : Summable left := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (x - (r : ℤ)) (x + (r : ℤ)))
    intro k hk
    have hx : (r : ℤ) < |x - k| := by
      rw [abs_sub_comm]
      exact abs_outside_window r x k hk
    simp [left, localJumpGram_zero_left hℓBand k x _ hx]
  have hRight : Summable right := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (y - (r : ℤ)) (y + (r : ℤ)))
    intro k hk
    have hy : (r : ℤ) < |y - k| := by
      rw [abs_sub_comm]
      exact abs_outside_window r y k hk
    simp [right, localJumpGram_zero_right hℓBand k _ y hy]
  have hSum : (∑' k : ℤ, (gain k - (1 / 2 : ℂ) * left k - (1 / 2 : ℂ) * right k)) =
      (∑' k : ℤ, gain k) - (1 / 2 : ℂ) * (∑' k : ℤ, left k) -
        (1 / 2 : ℂ) * (∑' k : ℤ, right k) := by
    let hl := hLeft.mul_left (1 / 2 : ℂ)
    let hr := hRight.mul_left (1 / 2 : ℂ)
    rw [(hGain.sub hl).tsum_sub hr, hGain.tsum_sub hl, tsum_mul_left, tsum_mul_left]
  change -Complex.I * ((∑' z : ℤ, h x z * f (z, y - z)) -
      (∑' z : ℤ, f (x, z - x) * h z y)) +
      (g : ℂ) * (∑' k : ℤ, (gain k - (1 / 2 : ℂ) * left k - (1 / 2 : ℂ) * right k)) =
    _ + (g : ℂ) * (∑' k : ℤ, gain k)
  rw [hSum, ← nonJump_finite_shifts r g h ℓ hHerm hhBand hℓBand hhShift hℓShift f x m]
  change -Complex.I * ((∑' z : ℤ, h x z * f (z, y - z)) -
      (∑' z : ℤ, f (x, z - x) * h z y)) +
      (g : ℂ) * ((∑' k : ℤ, gain k) - (1 / 2 : ℂ) * (∑' k : ℤ, left k) -
        (1 / 2 : ℂ) * (∑' k : ℤ, right k)) =
    -Complex.I * ((∑' z : ℤ, h x z * f (z, y - z)) -
      (∑' z : ℤ, f (x, z - x) * h z y)) -
      (g : ℂ) / 2 * ((∑' k : ℤ, left k) + (∑' k : ℤ, right k)) +
      (g : ℂ) * (∑' k : ℤ, gain k)
  ring

end KlausenLattice
