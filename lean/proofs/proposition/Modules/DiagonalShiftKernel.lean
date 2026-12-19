import Mathlib

open scoped ENNReal

namespace KlausenLattice

noncomputable abbrev LatticeSpace := lp (fun _ : ℤ × ℤ => ℂ) (2 : ENNReal)

private def advance : ℤ × ℤ ≃ ℤ × ℤ :=
  Equiv.addRight ((1, 1) : ℤ × ℤ)

private theorem exponent_pos : 0 < (2 : ENNReal).toReal := by norm_num

private noncomputable def shifted (f : LatticeSpace) : LatticeSpace :=
  ⟨fun p => f (advance p), memℓp_gen
    (advance.summable_iff.mpr ((lp.memℓp f).summable exponent_pos))⟩

private theorem shifted_norm (f : LatticeSpace) : ‖shifted f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow exponent_pos, lp.norm_eq_tsum_rpow exponent_pos]
  change ((∑' p : ℤ × ℤ, ‖f (advance p)‖ ^ (2 : ENNReal).toReal) ^
      (1 / (2 : ENNReal).toReal)) = _
  exact congrArg (fun t : ℝ => t ^ (1 / (2 : ENNReal).toReal))
    (advance.tsum_eq (fun p : ℤ × ℤ => ‖f p‖ ^ (2 : ENNReal).toReal))

/-- The simultaneous translation of both coordinates, by pullback. -/
noncomputable def diagonalShiftIsometry : LatticeSpace →ₗᵢ[ℂ] LatticeSpace where
  toFun := shifted
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' := shifted_norm

noncomputable def diagonalShift : LatticeSpace →L[ℂ] LatticeSpace :=
  diagonalShiftIsometry.toContinuousLinearMap

@[simp]
theorem diagonalShift_apply (f : LatticeSpace) (x y : ℤ) :
    diagonalShift f (x, y) = f (x + 1, y + 1) := rfl

theorem diagonalShift_norm (f : LatticeSpace) : ‖diagonalShift f‖ = ‖f‖ :=
  shifted_norm f

/-- An eigenvector for the diagonal shift would have unchanging modulus along
each infinite diagonal orbit, contradicting square summability. -/
theorem eq_zero_of_diagonalShift_eq_smul (f : LatticeSpace) (a : ℂ)
    (h : diagonalShift f = a • f) : f = 0 := by
  by_contra hf
  have hnorm : ‖f‖ = ‖a‖ * ‖f‖ := by
    calc
      ‖f‖ = ‖diagonalShift f‖ := (diagonalShift_norm f).symm
      _ = ‖a‖ * ‖f‖ := by rw [h, norm_smul]
  have ha : ‖a‖ = 1 := by
    have hp : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
    exact mul_right_cancel₀ hp (by simpa only [one_mul] using hnorm.symm :
      ‖a‖ * ‖f‖ = 1 * ‖f‖)
  have hstep (x y : ℤ) : ‖f (x + 1, y + 1)‖ = ‖f (x, y)‖ := by
    have hh := congrArg (fun g : LatticeSpace => g (x, y)) h
    change f (x + 1, y + 1) = a * f (x, y) at hh
    rw [hh, norm_mul, ha, one_mul]
  apply hf
  apply lp.ext
  funext p
  obtain ⟨x, y⟩ := p
  let orbit (n : ℕ) : ℤ × ℤ := (x + (n : ℤ), y + (n : ℤ))
  have hi : Function.Injective orbit := by
    intro m n hmn
    have hfst : x + (m : ℤ) = x + (n : ℤ) := congrArg Prod.fst hmn
    exact_mod_cast add_left_cancel hfst
  have hmodulus (n : ℕ) : ‖f (orbit n)‖ = ‖f (x, y)‖ := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
        simpa only [orbit, Nat.cast_succ, add_assoc] using
          (hstep (x + (n : ℤ)) (y + (n : ℤ))).trans ih
  have hs := ((lp.memℓp f).summable exponent_pos).comp_injective hi
  change Summable (fun n : ℕ => ‖f (orbit n)‖ ^ (2 : ENNReal).toReal) at hs
  simp_rw [hmodulus] at hs
  have hz := (summable_const_iff (β := ℕ) _).mp hs
  have hr : ‖f (x, y)‖ ^ (2 : ℕ) = 0 := by simpa using hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr)

/-- Every finite-dimensional subspace invariant under the diagonal translation is zero. -/
theorem eq_bot_of_finiteDimensional_diagonalShift_invariant
    (K : Submodule ℂ LatticeSpace) [FiniteDimensional ℂ K]
    (hK : ∀ f ∈ K, diagonalShift f ∈ K) : K = ⊥ := by
  by_contra hne
  let _ : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hne
  let R : K →ₗ[ℂ] K := diagonalShift.toLinearMap.restrict hK
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue R
  obtain ⟨f, hf⟩ := ha.exists_hasEigenvector
  have hr : R f = a • f := Module.End.mem_eigenspace_iff.mp hf.1
  have hshift : diagonalShift (f : LatticeSpace) = a • (f : LatticeSpace) :=
    congrArg Subtype.val hr
  have hz := eq_zero_of_diagonalShift_eq_smul (f : LatticeSpace) a hshift
  exact hf.2 (Subtype.ext hz)

/-- A bounded operator commuting with the diagonal shift has infinite-dimensional
kernel whenever its kernel is nonzero. -/
theorem not_finiteDimensional_ker_of_commutes (t : LatticeSpace →L[ℂ] LatticeSpace)
    (hcomm : ∀ f, t (diagonalShift f) = diagonalShift (t f))
    (hker : LinearMap.ker t.toLinearMap ≠ ⊥) :
    ¬FiniteDimensional ℂ (LinearMap.ker t.toLinearMap) := by
  intro hfin
  let _ := hfin
  apply hker
  apply eq_bot_of_finiteDimensional_diagonalShift_invariant
  intro f hf
  change t f = 0 at hf
  change t (diagonalShift f) = 0
  rw [hcomm, hf, map_zero]

end KlausenLattice
