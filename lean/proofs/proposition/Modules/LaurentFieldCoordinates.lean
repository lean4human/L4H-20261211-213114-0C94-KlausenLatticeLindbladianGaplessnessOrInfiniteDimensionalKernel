import LindbladFibers
import LaurentScalarSymbol

open scoped ENNReal BigOperators

namespace KlausenLattice

noncomputable def fieldCoefficient (a : ℤ → ℂ) (q : UnitCycle) (s : ℤ) : ℂ :=
  (-Complex.I * a (-s)) * fourier s q + Complex.I * star (a s)

theorem fieldCoefficient_continuous (a : ℤ → ℂ) (s : ℤ) :
    Continuous (fun q => fieldCoefficient a q s) :=
  (continuous_const.mul (fourier s).continuous).add continuous_const

private theorem laurentOffsets_neg_mem_iff (r : ℕ) (s : ℤ) :
    -s ∈ laurentOffsets r ↔ s ∈ laurentOffsets r := by
  simp only [laurentOffsets, Finset.mem_Icc]
  omega

theorem laurentField_eq_relativeLaurent (r : ℕ) (a : ℤ → ℂ) (q : UnitCycle) :
    laurentField (laurentOffsets r) a q =
      relativeLaurent (laurentOffsets r) (fieldCoefficient a q) := by
  simp only [laurentField, ContinuousMap.sum_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, shiftField, ContinuousMap.coe_mk, smul_smul, neg_zero,
    fourier_zero, mul_one, relativeLaurent, fieldCoefficient]
  have hsmul (s : ℤ) :
      ((-Complex.I * a (-s) * fourier s q + Complex.I * star (a s)) : ℂ) • relativeShift s =
        (-Complex.I * a (-s) * fourier s q) • relativeShift s +
          (Complex.I * star (a s)) • relativeShift s := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [smul_apply, add_apply, add_smul]
  simp_rw [hsmul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_equiv (Equiv.neg ℤ)
  · intro s
    exact (laurentOffsets_neg_mem_iff r s).symm
  · intro s hs
    change _ = ((-Complex.I*a (-(-s)))*fourier (-s) q) • relativeShift (-s)
    rw [neg_neg]


end KlausenLattice
