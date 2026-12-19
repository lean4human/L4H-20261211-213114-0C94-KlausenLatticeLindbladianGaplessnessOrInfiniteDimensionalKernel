import DiagonalShiftKernel

namespace KlausenLattice

private noncomputable def jumpContribution (ℓ : ℤ → ℤ → ℤ → ℂ)
    (ρ : ℤ × ℤ → ℂ) (k x y : ℤ) : ℂ :=
  (∑' u : ℤ, ∑' v : ℤ, ℓ k x u * ρ (u, v) * star (ℓ k y v)) -
    (1 / 2 : ℂ) * (∑' z : ℤ, (∑' w : ℤ, star (ℓ k w x) * ℓ k w z) * ρ (z, y)) -
    (1 / 2 : ℂ) * (∑' z : ℤ, ρ (x, z) * (∑' w : ℤ, star (ℓ k w z) * ℓ k w y))

/-- Entry of the lattice Lindblad generator in the matrix coordinate convention
of the target statement. -/
noncomputable def lindbladEntry (g : ℝ) (h : ℤ → ℤ → ℂ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (ρ : ℤ × ℤ → ℂ) (x y : ℤ) : ℂ :=
  -Complex.I * ((∑' z : ℤ, h x z * ρ (z, y)) - (∑' z : ℤ, ρ (x, z) * h z y)) +
    (g : ℂ) * (∑' k : ℤ, jumpContribution ℓ ρ k x y)

private theorem tsum_eq_of_shift (f g : ℤ → ℂ) (h : ∀ z, f z = g (z + 1)) :
    (∑' z : ℤ, f z) = ∑' z : ℤ, g z := by
  calc
    _ = ∑' z : ℤ, g (z + 1) := tsum_congr h
    _ = _ := (Equiv.addRight (1 : ℤ)).tsum_eq g

private theorem jumpContribution_shift (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hℓ : ∀ k x y, ℓ (k + 1) (x + 1) (y + 1) = ℓ k x y)
    (ρ : ℤ × ℤ → ℂ) (k x y : ℤ) :
    jumpContribution ℓ (fun p => ρ (p.1 + 1, p.2 + 1)) k x y =
      jumpContribution ℓ ρ (k + 1) (x + 1) (y + 1) := by
  have hGain :
      (∑' u : ℤ, ∑' v : ℤ, ℓ k x u * ρ (u + 1, v + 1) * star (ℓ k y v)) =
      ∑' u : ℤ, ∑' v : ℤ, ℓ (k + 1) (x + 1) u * ρ (u, v) * star (ℓ (k + 1) (y + 1) v) := by
    apply tsum_eq_of_shift
    intro u
    apply tsum_eq_of_shift
    intro v
    simp only [hℓ]
  have hLeft :
      (∑' z : ℤ, (∑' w : ℤ, star (ℓ k w x) * ℓ k w z) * ρ (z + 1, y + 1)) =
      ∑' z : ℤ, (∑' w : ℤ, star (ℓ (k + 1) w (x + 1)) * ℓ (k + 1) w z) * ρ (z, y + 1) := by
    apply tsum_eq_of_shift
    intro z
    congr 1
    apply tsum_eq_of_shift
    intro w
    simp only [hℓ]
  have hRight :
      (∑' z : ℤ, ρ (x + 1, z + 1) * (∑' w : ℤ, star (ℓ k w z) * ℓ k w y)) =
      ∑' z : ℤ, ρ (x + 1, z) * (∑' w : ℤ, star (ℓ (k + 1) w z) * ℓ (k + 1) w (y + 1)) := by
    apply tsum_eq_of_shift
    intro z
    congr 1
    apply tsum_eq_of_shift
    intro w
    simp only [hℓ]
  simp only [jumpContribution, hGain, hLeft, hRight]

/-- Simultaneous covariance of the Hamiltonian and jump coefficients makes
the entry formula equivariant under the forward diagonal shift. -/
theorem lindbladEntry_shift (g : ℝ) (h : ℤ → ℤ → ℂ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hh : ∀ x y, h (x + 1) (y + 1) = h x y)
    (hℓ : ∀ k x y, ℓ (k + 1) (x + 1) (y + 1) = ℓ k x y)
    (ρ : ℤ × ℤ → ℂ) (x y : ℤ) :
    lindbladEntry g h ℓ (fun p => ρ (p.1 + 1, p.2 + 1)) x y =
      lindbladEntry g h ℓ ρ (x + 1) (y + 1) := by
  have hLeft :
      (∑' z : ℤ, h x z * ρ (z + 1, y + 1)) =
      ∑' z : ℤ, h (x + 1) z * ρ (z, y + 1) := by
    apply tsum_eq_of_shift
    intro z
    simp only [hh]
  have hRight :
      (∑' z : ℤ, ρ (x + 1, z + 1) * h z y) =
      ∑' z : ℤ, ρ (x + 1, z) * h z (y + 1) := by
    apply tsum_eq_of_shift
    intro z
    simp only [hh]
  have hJump :
      (∑' k : ℤ, jumpContribution ℓ (fun p => ρ (p.1 + 1, p.2 + 1)) k x y) =
      ∑' k : ℤ, jumpContribution ℓ ρ k (x + 1) (y + 1) :=
    tsum_eq_of_shift _ _ (fun k => jumpContribution_shift ℓ hℓ ρ k x y)
  simp only [lindbladEntry, hLeft, hRight, hJump]

theorem commutes_diagonalShift_of_lindbladEntry (g : ℝ) (h : ℤ → ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hh : ∀ x y, h (x + 1) (y + 1) = h x y)
    (hℓ : ∀ k x y, ℓ (k + 1) (x + 1) (y + 1) = ℓ k x y)
    (t : LatticeSpace →L[ℂ] LatticeSpace)
    (hformula : ∀ (ρ : LatticeSpace) (x y : ℤ),
      t ρ (x, y) = lindbladEntry g h ℓ (fun p => ρ p) x y) :
    ∀ ρ, t (diagonalShift ρ) = diagonalShift (t ρ) := by
  intro ρ
  apply lp.ext
  funext p
  obtain ⟨x, y⟩ := p
  change t (diagonalShift ρ) (x, y) = diagonalShift (t ρ) (x, y)
  rw [diagonalShift_apply, hformula, hformula]
  exact lindbladEntry_shift g h ℓ hh hℓ (fun p => ρ p) x y

end KlausenLattice
