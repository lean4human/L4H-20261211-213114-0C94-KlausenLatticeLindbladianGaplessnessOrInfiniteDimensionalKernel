import FourierShift
import VectorFourierBasis

open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace KlausenLattice

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable abbrev ScalarFourierSpace := Lp ℂ 2 unitCycleMeasure

/-- The Fourier transform on the relative-coordinate lattice. -/
noncomputable def relativeFourier : RelativeSpace ≃ₗᵢ[ℂ] ScalarFourierSpace :=
  (fourierBasis (T := 1)).repr.symm

theorem relativeFourier_single_ae (m : ℤ) :
    ∀ᵐ θ ∂unitCycleMeasure,
      relativeFourier (lp.single 2 m 1) θ = fourier m θ := by
  have hb := (fourierBasis (T := 1)).repr_symm_single m
  change relativeFourier (lp.single 2 m 1) = _ at hb
  rw [hb, coe_fourierBasis]
  exact coeFn_fourierLp (T := 1) 2 m

private noncomputable def scalarField (b : C(UnitCycle, ℂ)) :
    C(UnitCycle, ℂ →L[ℂ] ℂ) :=
  ⟨fun θ => algebraMap ℂ (ℂ →L[ℂ] ℂ) (b θ),
    (algebraMapCLM ℂ (ℂ →L[ℂ] ℂ)).continuous.comp b.continuous⟩

/-- Multiplication by a continuous scalar function on the relative Fourier space. -/
noncomputable def scalarFourierMultiplication (b : C(UnitCycle, ℂ)) :
    ScalarFourierSpace →L[ℂ] ScalarFourierSpace :=
  Klausen.fiberwiseMultiplication (μ := unitCycleMeasure) (p := 2) (scalarField b)

theorem scalarFourierMultiplication_apply_ae (b : C(UnitCycle, ℂ))
    (u : ScalarFourierSpace) :
    scalarFourierMultiplication b u =ᵐ[unitCycleMeasure] fun θ => b θ * u θ := by
  filter_upwards [Klausen.fiberwiseMultiplication_apply_ae (p := 2) (scalarField b) u]
    with θ hθ
  simpa [scalarFourierMultiplication, scalarField, Algebra.algebraMap_eq_smul_one,
    smul_apply, smul_eq_mul] using hθ

private theorem relativeFourier_shift_intertwine (s : ℤ) :
    relativeFourier.toContinuousLinearEquiv.toContinuousLinearMap ∘L relativeShift s =
      scalarFourierMultiplication (fourier (-s)) ∘L
        relativeFourier.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply lp.ext_continuousLinearMap (by simp)
  intro m
  apply ContinuousLinearMap.ext
  intro c
  change relativeFourier (relativeShift s (lp.single 2 m c)) =
      scalarFourierMultiplication (fourier (-s)) (relativeFourier (lp.single 2 m c))
  have hc : (lp.single 2 m c : RelativeSpace) = c • (lp.single 2 m 1 : RelativeSpace) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hc, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [relativeShift_single]
  apply Lp.ext
  filter_upwards [relativeFourier_single_ae (m - s), relativeFourier_single_ae m,
    scalarFourierMultiplication_apply_ae (fourier (-s))
      (relativeFourier (lp.single 2 m 1))] with θ hl hr hm
  rw [hl, hm, hr, show m - s = -s + m by omega, fourier_add]

theorem relativeFourier_conj_shift (s : ℤ) :
    relativeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv (relativeShift s) =
      scalarFourierMultiplication (fourier (-s)) := by
  apply ContinuousLinearMap.ext
  intro u
  have ht := congrArg (fun A : RelativeSpace →L[ℂ] ScalarFourierSpace =>
    A (relativeFourier.symm u)) (relativeFourier_shift_intertwine s)
  simpa [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply] using ht

private noncomputable def scalarMultiplierLinear :
    C(UnitCycle, ℂ) →ₗ[ℂ] (ScalarFourierSpace →L[ℂ] ScalarFourierSpace) where
  toFun := scalarFourierMultiplication
  map_add' a b := by
    change Klausen.fiberwiseMultiplicationStarAlgHom (μ := unitCycleMeasure)
      (scalarField (a + b)) = _
    rw [show scalarField (a + b) = scalarField a + scalarField b by
      apply ContinuousMap.ext
      intro θ
      change algebraMap ℂ (ℂ →L[ℂ] ℂ) (a θ + b θ) =
        algebraMap ℂ (ℂ →L[ℂ] ℂ) (a θ) + algebraMap ℂ (ℂ →L[ℂ] ℂ) (b θ)
      exact map_add _ _ _]
    exact map_add _ _ _
  map_smul' c a := by
    change Klausen.fiberwiseMultiplicationStarAlgHom (μ := unitCycleMeasure)
      (scalarField (c • a)) = _
    rw [show scalarField (c • a) = c • scalarField a by
      apply ContinuousMap.ext
      intro θ
      change (algebraMapCLM ℂ (ℂ →L[ℂ] ℂ)) (c • a θ) =
        c • (algebraMapCLM ℂ (ℂ →L[ℂ] ℂ)) (a θ)
      exact map_smul _ _ _]
    exact map_smul _ _ _

/-- Finite Laurent polynomial in the relative pullback shifts. -/
noncomputable def relativeLaurent (S : Finset ℤ) (a : ℤ → ℂ) :
    RelativeSpace →L[ℂ] RelativeSpace :=
  ∑ s ∈ S, a s • relativeShift s

/-- Symbol with the sign induced by the positive Fourier basis. -/
noncomputable def relativeLaurentSymbol (S : Finset ℤ) (a : ℤ → ℂ) :
    C(UnitCycle, ℂ) :=
  ∑ s ∈ S, a s • fourier (-s)

@[simp] theorem relativeLaurentSymbol_apply (S : Finset ℤ) (a : ℤ → ℂ) (θ : UnitCycle) :
    relativeLaurentSymbol S a θ = ∑ s ∈ S, a s * fourier (-s) θ := by
  simp [relativeLaurentSymbol, ContinuousMap.sum_apply, smul_eq_mul]

theorem relativeFourier_conj_laurent (S : Finset ℤ) (a : ℤ → ℂ) :
    relativeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv (relativeLaurent S a) =
      scalarFourierMultiplication (relativeLaurentSymbol S a) := by
  change relativeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv
    (∑ s ∈ S, a s • relativeShift s) = scalarMultiplierLinear (∑ s ∈ S, a s • fourier (-s))
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul scalarMultiplierLinear]
  change relativeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv.toLinearEquiv
    (a s • relativeShift s) = a s • scalarFourierMultiplication (fourier (-s))
  rw [map_smul]
  change a s • relativeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv
    (relativeShift s) = _
  rw [relativeFourier_conj_shift]

/-- The exact spectrum of a finite Laurent polynomial on the full relative lattice. -/
theorem spectrum_relativeLaurent (S : Finset ℤ) (a : ℤ → ℂ) :
    spectrum ℂ (relativeLaurent S a) =
      Set.range (fun θ : UnitCycle => ∑ s ∈ S, a s * fourier (-s) θ) := by
  rw [← AlgEquiv.spectrum_eq
    relativeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv (relativeLaurent S a),
    relativeFourier_conj_laurent]
  unfold scalarFourierMultiplication scalarField
  rw [Klausen.spectrum_scalarMultiplication]
  change Set.range (fun θ => relativeLaurentSymbol S a θ) = _
  congr 1
  funext θ
  exact relativeLaurentSymbol_apply S a θ

/-- Continuous Laurent coefficients yield a continuous joint symbol. -/
theorem relativeLaurentSymbol_continuous_uncurry (S : Finset ℤ) (a : UnitCycle → ℤ → ℂ)
    (ha : ∀ s ∈ S, Continuous (fun q => a q s)) :
    Continuous (fun p : UnitCycle × UnitCycle => relativeLaurentSymbol S (a p.1) p.2) := by
  simp only [relativeLaurentSymbol_apply]
  exact continuous_finsetSum S (fun s hs => ((ha s hs).comp continuous_fst).mul
    ((fourier (-s)).continuous.comp continuous_snd))

theorem iUnion_spectrum_relativeLaurent (S : Finset ℤ) (a : UnitCycle → ℤ → ℂ) :
    (⋃ q, spectrum ℂ (relativeLaurent S (a q))) =
      Set.range (fun p : UnitCycle × UnitCycle => relativeLaurentSymbol S (a p.1) p.2) := by
  ext z
  constructor
  · intro hz
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hz
    rw [spectrum_relativeLaurent] at hq
    obtain ⟨θ, hθ⟩ := hq
    exact ⟨(q, θ), (relativeLaurentSymbol_apply S (a q) θ).trans hθ⟩
  · rintro ⟨⟨q, θ⟩, hθ⟩
    apply Set.mem_iUnion.mpr
    refine ⟨q, ?_⟩
    rw [spectrum_relativeLaurent]
    exact ⟨θ, (relativeLaurentSymbol_apply S (a q) θ).symm.trans hθ⟩

end KlausenLattice
