import Mathlib

open MeasureTheory
open scoped ENNReal

namespace Klausen

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E]
  {μ : Measure X}

section Multiplication

variable [NormedSpace ℂ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem multiplication_memLp (A : C(X, E →L[ℂ] E)) (f : Lp E p μ) :
    MemLp (fun x => A x (f x)) p μ :=
  (Lp.memLp f).of_le_mul
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (A.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f)))
    (Filter.Eventually.of_forall fun x => ((A x).le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _)))

/-- Pointwise action of a norm-continuous operator family on a Bochner Lp space. -/
noncomputable def fiberwiseMultiplication (A : C(X, E →L[ℂ] E)) :
    Lp E p μ →L[ℂ] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (multiplication_memLp A f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(multiplication_memLp A (f + g)).coeFn_toLp,
          (multiplication_memLp A f).coeFn_toLp, (multiplication_memLp A g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((multiplication_memLp A f).toLp _)
            ((multiplication_memLp A g).toLp _)] with x hfg hf hg ha hsum
        simp only [hfg, ha, hsum, Pi.add_apply, hf, hg, map_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(multiplication_memLp A (c • f)).coeFn_toLp,
          (multiplication_memLp A f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((multiplication_memLp A f).toLp _)] with x hcf hf hs hsmul
        simp only [hcf, hs, hsmul, Pi.smul_apply, hf, map_smul, RingHom.id_apply] }
    ‖A‖ (fun f => Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(multiplication_memLp A f).coeFn_toLp] with x h
      exact (congrArg norm h).le.trans (((A x).le_opNorm (f x)).trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))))

theorem fiberwiseMultiplication_apply_ae (A : C(X, E →L[ℂ] E)) (f : Lp E p μ) :
    fiberwiseMultiplication A f =ᵐ[μ] fun x => A x (f x) :=
  (multiplication_memLp A f).coeFn_toLp

end Multiplication

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- In the continuous mapping algebra, invertibility is pointwise. -/
theorem continuousMap_spectrum_eq_iUnion {B : Type*}
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (A : C(X, B)) : spectrum ℂ A = ⋃ x, spectrum ℂ (A x) := by
  ext z
  rw [spectrum.mem_iff, ContinuousMap.isUnit_iff_forall_isUnit]
  push Not
  simp [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]


section Spectrum

variable [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Multiplication represents continuous operator fields on the Bochner Hilbert space. -/
noncomputable def fiberwiseMultiplicationStarAlgHom :
    C(X, E →L[ℂ] E) →⋆ₐ[ℂ] (Lp E 2 μ →L[ℂ] Lp E 2 μ) where
  toFun := fiberwiseMultiplication
  map_one' := by
    ext f
    filter_upwards [fiberwiseMultiplication_apply_ae (1 : C(X, E →L[ℂ] E)) f]
      with x hx
    simpa only [ContinuousMap.one_apply, one_apply_eq_self] using hx
  map_mul' A B := by
    ext f
    filter_upwards [fiberwiseMultiplication_apply_ae (A * B) f,
      fiberwiseMultiplication_apply_ae A (fiberwiseMultiplication B f),
      fiberwiseMultiplication_apply_ae B f] with x hAB hA hB
    change (fiberwiseMultiplication (A * B) f) x =
      (fiberwiseMultiplication A (fiberwiseMultiplication B f)) x
    rw [hAB, hA, hB, ContinuousMap.mul_apply, mul_apply_eq_comp]
  map_zero' := by
    ext f
    filter_upwards [fiberwiseMultiplication_apply_ae (0 : C(X, E →L[ℂ] E)) f,
      Lp.coeFn_zero E 2 μ] with x hx hz
    change (fiberwiseMultiplication (0 : C(X, E →L[ℂ] E)) f) x = (0 : Lp E 2 μ) x
    rw [hx, hz]
    rfl
  map_add' A B := by
    ext f
    filter_upwards [fiberwiseMultiplication_apply_ae (A + B) f,
      fiberwiseMultiplication_apply_ae A f, fiberwiseMultiplication_apply_ae B f,
      Lp.coeFn_add (fiberwiseMultiplication A f) (fiberwiseMultiplication B f)]
      with x hAB hA hB hsum
    change (fiberwiseMultiplication (A + B) f) x =
      (fiberwiseMultiplication A f + fiberwiseMultiplication B f) x
    simp only [hAB, hsum, Pi.add_apply, hA, hB, ContinuousMap.add_apply,
      add_apply]
  commutes' c := by
    ext f
    filter_upwards [fiberwiseMultiplication_apply_ae (algebraMap ℂ C(X, E →L[ℂ] E) c) f,
      Lp.coeFn_smul c f] with x hL hR
    rw [hL]
    simp only [hR, Pi.smul_apply,
      Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_apply, one_apply_eq_self]
  map_star' A := by
    change fiberwiseMultiplication (star A) = star (fiberwiseMultiplication A (μ := μ) (p := 2))
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro f g
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [fiberwiseMultiplication_apply_ae (star A) f,
      fiberwiseMultiplication_apply_ae A g] with x hA hB
    rw [hA, hB, ContinuousMap.star_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

variable [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem fiberwiseMultiplicationStarAlgHom_injective :
    Function.Injective (fiberwiseMultiplicationStarAlgHom (X := X) (E := E) (μ := μ)) := by
  intro A B h
  ext x v
  let f := Lp.const 2 μ v
  have hf : (fun y => A y v) =ᵐ[μ] fun y => B y v := by
    filter_upwards [fiberwiseMultiplication_apply_ae A f,
      fiberwiseMultiplication_apply_ae B f, Lp.coeFn_const 2 μ v] with y hA hB hconst
    change fiberwiseMultiplication A = fiberwiseMultiplication B at h
    rw [h, hB] at hA
    rw [hconst] at hA
    exact hA.symm
  have heq := ((A.continuous.clm_apply continuous_const).ae_eq_iff_eq μ
    (B.continuous.clm_apply continuous_const)).mp hf
  exact congrFun heq x

/-- The spectrum of multiplication by a continuous field on a compact base is the
union of the pointwise spectra, for a finite measure of full support. -/
theorem spectrum_fiberwiseMultiplication (A : C(X, E →L[ℂ] E)) :
    spectrum ℂ (fiberwiseMultiplication A (p := 2) (μ := μ)) = ⋃ x, spectrum ℂ (A x) := by
  let φ := fiberwiseMultiplicationStarAlgHom (X := X) (E := E) (μ := μ)
  have hφ : Function.Injective φ := fiberwiseMultiplicationStarAlgHom_injective
  have hIsom := NonUnitalStarAlgHom.isometry φ hφ
  let : IsClosed ((φ.range : StarSubalgebra ℂ _) : Set (Lp E 2 μ →L[ℂ] Lp E 2 μ)) :=
    hIsom.isClosedEmbedding.isClosed_range
  let e := StarAlgEquiv.ofInjective φ hφ
  calc
    spectrum ℂ (fiberwiseMultiplication A (p := 2) (μ := μ)) =
        spectrum ℂ (e A) := (StarSubalgebra.spectrum_eq φ.range (a := e A)).symm
    _ = spectrum ℂ A := AlgEquiv.spectrum_eq e.toAlgEquiv A
    _ = ⋃ x, spectrum ℂ (A x) := continuousMap_spectrum_eq_iUnion A

end Spectrum


section Scalar

variable {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- The spectrum of scalar multiplication on L² is the range of its symbol. -/
theorem spectrum_scalarMultiplication (f : C(X, ℂ)) :
    spectrum ℂ
        (fiberwiseMultiplication
          (⟨fun x => algebraMap ℂ (ℂ →L[ℂ] ℂ) (f x),
            (algebraMapCLM ℂ (ℂ →L[ℂ] ℂ)).continuous.comp f.continuous⟩ :
              C(X, ℂ →L[ℂ] ℂ)) (p := 2) (μ := μ)) =
      Set.range f := by
  rw [spectrum_fiberwiseMultiplication]
  change (⋃ x, spectrum ℂ (algebraMap ℂ (ℂ →L[ℂ] ℂ) (f x))) = Set.range f
  simp only [spectrum.scalar_eq, Set.iUnion_singleton_eq_range]

end Scalar

end Klausen
