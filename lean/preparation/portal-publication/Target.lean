import Mathlib

open scoped BigOperators ENNReal

def wishpool_target_prop : Prop :=
  let E := lp (fun _ : ℤ × ℤ => ℂ) (2 : ENNReal)
  let entry (g : ℝ) (h : ℤ → ℤ → ℂ) (ℓ : ℤ → ℤ → ℤ → ℂ)
      (ρ : (ℤ × ℤ) → ℂ) (x y : ℤ) : ℂ :=
    -Complex.I * ((∑' z : ℤ, h x z * ρ (z, y)) -
      (∑' z : ℤ, ρ (x, z) * h z y)) +
    (g : ℂ) * (∑' k : ℤ,
      ((∑' u : ℤ, ∑' v : ℤ, ℓ k x u * ρ (u, v) * star (ℓ k y v)) -
      (1 / 2 : ℂ) * (∑' z : ℤ,
        (∑' w : ℤ, star (ℓ k w x) * ℓ k w z) * ρ (z, y)) -
      (1 / 2 : ℂ) * (∑' z : ℤ,
        ρ (x, z) * (∑' w : ℤ, star (ℓ k w z) * ℓ k w y))))
  ∀ (r : ℕ) (g : ℝ) (h : ℤ → ℤ → ℂ) (ℓ : ℤ → ℤ → ℤ → ℂ),
    0 < g →
    (∀ x y, h x y = star (h y x)) →
    (∀ x y, (r : ℤ) < |x - y| → h x y = 0) →
    (∀ k x y, (r : ℤ) < max |x - k| |y - k| → ℓ k x y = 0) →
    (∀ x y, h (x + 1) (y + 1) = h x y) →
    (∀ k x y, ℓ (k + 1) (x + 1) (y + 1) = ℓ k x y) →
    ∀ (t : E →L[ℂ] E),
      (∀ (ρ : E) (x y : ℤ), t ρ (x, y) = entry g h ℓ (fun p => ρ p) x y) →
      (0 : ℂ) ∈ spectrum ℂ t →
      (∀ ε : ℝ, 0 < ε → ∃ z : ℂ, z ∈ spectrum ℂ t ∧ z ≠ 0 ∧ ‖z‖ < ε) ∨
      ¬FiniteDimensional ℂ (LinearMap.ker t.toLinearMap)
