import LocalZeroPersistence
import FiberKernelSection

open scoped Ring Topology BigOperators
open Function Set Filter

namespace KlausenLattice

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private theorem isUnit_one_add_comp_of_swap
    (i : V →L[ℂ] E) (j : E →L[ℂ] V)
    (h : IsUnit (1 + j.comp i)) : IsUnit (1 + i.comp j) := by
  have hj := ContinuousLinearMap.isUnit_iff_bijective.mp h
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro x y hxy
    change x + i (j x) = y + i (j y) at hxy
    have hJ : j x = j y := hj.injective (by
      change j x + j (i (j x)) = j y + j (i (j y))
      simpa only [map_add] using congrArg j hxy)
    exact add_right_cancel (by simpa only [hJ] using hxy)
  · intro x
    obtain ⟨y, hy⟩ := hj.surjective (j x)
    change y + j (i y) = j x at hy
    refine ⟨x - i y, ?_⟩
    change x - i y + i (j (x - i y)) = x
    rw [map_sub, ← hy, add_sub_cancel_right, sub_add_cancel]

/-- The two rectangular products give equivalent invertibility tests after adding the identity. -/
theorem isUnit_one_add_comp_iff (i : V →L[ℂ] E) (j : E →L[ℂ] V) :
    IsUnit (1 + i.comp j) ↔ IsUnit (1 + j.comp i) :=
  ⟨isUnit_one_add_comp_of_swap j i, isUnit_one_add_comp_of_swap i j⟩

/-- The finite-dimensional operator that determines invertibility of the perturbed operator. -/
noncomputable def finiteFredholmOperator (i : V →L[ℂ] E) (j : E →L[ℂ] V)
    (D : E →L[ℂ] E) : V →L[ℂ] V :=
  1 + j.comp ((Ring.inverse D).comp i)

/-- Reduce a bounded invertible operator plus the product of two rectangular maps
to the associated finite-dimensional invertibility test. -/
theorem isUnit_add_comp_iff (i : V →L[ℂ] E) (j : E →L[ℂ] V)
    (D : E →L[ℂ] E) (hD : IsUnit D) :
    IsUnit (D + i.comp j) ↔ IsUnit (finiteFredholmOperator i j D) := by
  let J := j.comp (Ring.inverse D)
  have hfact : (1 + i.comp J) * D = D + i.comp j := by
    apply ContinuousLinearMap.ext
    intro x
    change D x + i (j (Ring.inverse D (D x))) = D x + i (j x)
    have he := DFunLike.congr_fun (Ring.inverse_mul_cancel D hD) x
    change Ring.inverse D (D x) = x at he
    rw [he]
  have hiff : IsUnit (D + i.comp j) ↔ IsUnit (1 + i.comp J) := by
    constructor
    · intro h
      have hInv := (hD.unit⁻¹).isUnit
      have hInvEq : (↑hD.unit⁻¹ : E →L[ℂ] E) = Ring.inverse D := by
        exact (Ring.inverse_unit hD.unit).symm.trans (congrArg Ring.inverse hD.unit_spec)
      rw [hInvEq] at hInv
      have hMul := h.mul hInv
      rwa [← hfact, mul_assoc, Ring.mul_inverse_cancel D hD, mul_one] at hMul
    · intro h
      rw [← hfact]
      exact h.mul hD
  exact hiff.trans (isUnit_one_add_comp_iff i J)

omit [CompleteSpace E] [CompleteSpace V] in
/-- A nullvector of the compressed operator lifts through a resolvent and
the inclusion to a nullvector of the perturbed operator. -/
theorem add_comp_lift_kernel (i : V →L[ℂ] E) (j : E →L[ℂ] V)
    (D : E →L[ℂ] E) (hD : IsUnit D) {v : V}
    (hv : finiteFredholmOperator i j D v = 0) :
    (D + i.comp j) (Ring.inverse D (i v)) = 0 := by
  have he := DFunLike.congr_fun (Ring.mul_inverse_cancel D hD) (i v)
  change D (Ring.inverse D (i v)) = i v at he
  change v + j (Ring.inverse D (i v)) = 0 at hv
  change D (Ring.inverse D (i v)) + i (j (Ring.inverse D (i v))) = 0
  rw [he, ← map_add, hv, map_zero]

variable [FiniteDimensional ℂ V]

/-- The determinant vanishes exactly when the operator with finite-rank
perturbation fails to be invertible. -/
theorem not_isUnit_add_comp_iff_det_eq_zero (i : V →L[ℂ] E) (j : E →L[ℂ] V)
    (D : E →L[ℂ] E) (hD : IsUnit D) :
    ¬ IsUnit (D + i.comp j) ↔ (finiteFredholmOperator i j D).det = 0 := by
  rw [isUnit_add_comp_iff i j D hD, ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
    LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact not_ne_iff

/-- A complex number outside the unperturbed spectrum is in the perturbed
spectrum exactly when the compressed determinant vanishes. -/
theorem mem_spectrum_add_comp_iff_det_eq_zero (i : V →L[ℂ] E)
    (j : E →L[ℂ] V) (T : E →L[ℂ] E) (z : ℂ)
    (hD : IsUnit (T - algebraMap ℂ _ z)) :
    z ∈ spectrum ℂ (T + i.comp j) ↔
      (finiteFredholmOperator i j (T - algebraMap ℂ _ z)).det = 0 := by
  rw [spectrum.mem_iff, show algebraMap ℂ (E →L[ℂ] E) z - (T + i.comp j) =
    -(T - algebraMap ℂ _ z + i.comp j) by abel, IsUnit.neg_iff]
  exact
    not_isUnit_add_comp_iff_det_eq_zero i j (T - algebraMap ℂ _ z) hD


section AnalyticDeterminant

variable {Q : Type*} [TopologicalSpace Q]

/-- The finite determinant as a function of the fiber and the spectral parameter. -/
noncomputable def finiteFredholmDeterminant (i : V →L[ℂ] E)
    (J : C(Q, E →L[ℂ] V)) (T : C(Q, E →L[ℂ] E)) (q : Q) (z : ℂ) : ℂ :=
  (finiteFredholmOperator i (J q) (T q - algebraMap ℂ _ z)).det

omit [CompleteSpace V] in
private theorem differentiableAt_det {G : ℂ → V →L[ℂ] V} {z : ℂ}
    (hG : DifferentiableAt ℂ G z) : DifferentiableAt ℂ (fun w => (G w).det) z := by
  classical
  let b := Module.finBasis ℂ V
  have entry (k l : Fin (Module.finrank ℂ V)) :
      DifferentiableAt ℂ (fun w => (LinearMap.toMatrix b b (G w).toLinearMap) k l) z := by
    simp only [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
    exact ((b.coord k).toContinuousLinearMap).differentiableAt.comp z
      (hG.clm_apply (differentiableAt_const (b l)))
  change DifferentiableAt ℂ (fun w => LinearMap.det (G w).toLinearMap) z
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
  apply DifferentiableAt.fun_sum
  intro σ _
  exact (DifferentiableAt.fun_finsetProd (fun k _ => entry (σ k) k)).const_smul _

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
/-- Joint continuity holds wherever the unperturbed operator has a resolvent. -/
theorem continuousOn_finiteFredholmDeterminant (i : V →L[ℂ] E)
    (J : C(Q, E →L[ℂ] V)) (T : C(Q, E →L[ℂ] E)) {s : Set (Q × ℂ)}
    (hD : ∀ qz ∈ s, IsUnit (T qz.1 - algebraMap ℂ _ qz.2)) :
    ContinuousOn (Function.uncurry (finiteFredholmDeterminant i J T)) s := by
  let D (qz : Q × ℂ) := T qz.1 - algebraMap ℂ (E →L[ℂ] E) qz.2
  have hDcont : Continuous D :=
    (T.continuous.comp continuous_fst).sub
      ((algebraMapCLM ℂ (E →L[ℂ] E)).continuous.comp continuous_snd)
  have hInv : ContinuousOn (fun qz => Ring.inverse (D qz)) s := by
    intro qz hqz
    have hi : ContinuousAt Ring.inverse (D qz) :=
      (differentiableAt_inverse (𝕜 := ℂ) (hD qz hqz)).continuousAt
    exact hi.comp_continuousWithinAt hDcont.continuousWithinAt
  have hJ : Continuous fun qz : Q × ℂ => J qz.1 := J.continuous.comp continuous_fst
  exact ContinuousLinearMap.continuous_det.comp_continuousOn
    (continuousOn_const.add (hJ.continuousOn.clm_comp (hInv.clm_comp continuousOn_const)))

omit [CompleteSpace V] in
/-- At every resolvent point the finite determinant is holomorphic in the spectral variable. -/
theorem differentiableAt_finiteFredholmDeterminant (i : V →L[ℂ] E)
    (J : C(Q, E →L[ℂ] V)) (T : C(Q, E →L[ℂ] E)) (q : Q) {z : ℂ}
    (hD : IsUnit (T q - algebraMap ℂ _ z)) :
    DifferentiableAt ℂ (finiteFredholmDeterminant i J T q) z := by
  let D (w : ℂ) := T q - algebraMap ℂ (E →L[ℂ] E) w
  have hDdiff : DifferentiableAt ℂ D z :=
    (differentiableAt_const (T q)).sub (algebraMapCLM ℂ (E →L[ℂ] E)).differentiableAt
  exact differentiableAt_det
    ((differentiableAt_const (1 : V →L[ℂ] V)).add ((differentiableAt_const (J q)).clm_comp
      ((hDdiff.inverse hD).clm_comp (differentiableAt_const i))))

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
/-- Resolvent applied to an inclusion gives a continuous transfer to the ambient space. -/
theorem continuous_resolvent_comp (i : V →L[ℂ] E) (T : C(Q, E →L[ℂ] E))
    (hT : ∀ q, IsUnit (T q)) :
    Continuous (fun q => (Ring.inverse (T q)).comp i) := by
  have hInv : Continuous (fun q => Ring.inverse (T q)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (differentiableAt_inverse (𝕜 := ℂ) (hT q)).continuousAt.comp T.continuous.continuousAt
  exact hInv.clm_comp continuous_const

private noncomputable def clipToDisk (R : ℝ) (z : ℂ) : ℂ :=
  (R / max R ‖z‖) • z

private theorem continuous_clipToDisk {R : ℝ} (hR : 0 < R) :
    Continuous (clipToDisk R) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun z => (hR.trans_le (le_max_left R ‖z‖)).ne')).smul continuous_id

private theorem clipToDisk_mem {R : ℝ} (hR : 0 < R) (z : ℂ) :
    clipToDisk R z ∈ Metric.closedBall (0 : ℂ) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hDen : 0 < max R ‖z‖ := hR.trans_le (le_max_left _ _)
  rw [clipToDisk, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hDen)]
  calc
    R / max R ‖z‖ * ‖z‖ ≤ R / max R ‖z‖ * max R ‖z‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos hR hDen).le
    _ = R := div_mul_cancel₀ _ hDen.ne'

private theorem clipToDisk_eq_self {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) R) : clipToDisk R z = z := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [clipToDisk, max_eq_left hz, div_self hR.ne', one_smul]

/-- An isolated spectral zero detected by the finite determinant persists in all nearby fibers. -/
theorem eventually_singular_finiteFredholmOperator (i : V →L[ℂ] E)
    (J : C(Q, E →L[ℂ] V)) (T : C(Q, E →L[ℂ] E)) (q₀ : Q)
    (R : ℝ) (hR : 0 < R)
    (hD : ∀ q z, z ∈ Metric.closedBall (0 : ℂ) R → IsUnit (T q - algebraMap ℂ _ z))
    (hGap : ∀ q z, z ∈ Metric.closedBall (0 : ℂ) R → z ≠ 0 →
      z ∉ spectrum ℂ (T q + i.comp (J q)))
    (hZero : (0 : ℂ) ∈ spectrum ℂ (T q₀ + i.comp (J q₀))) :
    ∀ᶠ q in 𝓝 q₀, ¬ IsUnit (finiteFredholmOperator i (J q) (T q)) := by
  let f (q : Q) (z : ℂ) := finiteFredholmDeterminant i J T q (clipToDisk R z)
  have hEq (q : Q) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
      f q z = finiteFredholmDeterminant i J T q z := by
    dsimp only [f]
    rw [clipToDisk_eq_self hR hz]
  have hc : Continuous (Function.uncurry f) := by
    let clipPair (qz : Q × ℂ) := (qz.1, clipToDisk R qz.2)
    have hP : Continuous clipPair :=
      continuous_fst.prodMk ((continuous_clipToDisk hR).comp continuous_snd)
    let S := (Set.univ : Set Q) ×ˢ Metric.closedBall (0 : ℂ) R
    have hC : ContinuousOn (Function.uncurry (finiteFredholmDeterminant i J T)) S :=
      continuousOn_finiteFredholmDeterminant i J T (fun qz hqz => hD qz.1 qz.2 hqz.2)
    have hMap : Set.MapsTo clipPair Set.univ S :=
      fun qz _ => Set.mem_prod.mpr ⟨Set.mem_univ _, clipToDisk_mem hR qz.2⟩
    change Continuous (Function.uncurry (finiteFredholmDeterminant i J T) ∘ clipPair)
    exact continuousOn_univ.mp (hC.comp hP.continuousOn hMap)
  have hd (q : Q) : DifferentiableOn ℂ (f q) (Metric.ball (0 : ℂ) R) := by
    refine DifferentiableOn.congr (f := finiteFredholmDeterminant i J T q)
      (fun z hz => (differentiableAt_finiteFredholmDeterminant i J T q
        (hD q z (Metric.ball_subset_closedBall hz))).differentiableWithinAt) ?_
    exact fun z hz => hEq q z (Metric.ball_subset_closedBall hz)
  have hGap' (q : Q) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) (hnz : z ≠ 0) :
      f q z ≠ 0 := by
    rw [hEq q z hz]
    exact fun hz' => hGap q z hz hnz
      ((mem_spectrum_add_comp_iff_det_eq_zero i (J q) (T q) z (hD q z hz)).mpr hz')
  have hDisk : (0 : ℂ) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hR.le
  have h0 : f q₀ 0 = 0 := by
    rw [hEq q₀ 0 hDisk]
    exact (mem_spectrum_add_comp_iff_det_eq_zero i (J q₀) (T q₀) 0 (hD q₀ 0 hDisk)).mp hZero
  filter_upwards [eventual_zero_of_punctured_disk_nonzero f q₀ R hR hc hd hGap' h0] with q hq
  rw [hEq q 0 hDisk] at hq
  have he : (finiteFredholmOperator i (J q) (T q)).det = 0 := by
    simpa only [finiteFredholmDeterminant, map_zero, sub_zero] using hq
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]
  simpa only [ContinuousLinearMap.det] using not_not_intro he

end AnalyticDeterminant


section BochnerKernel

open MeasureTheory
open scoped ENNReal

variable {Q E V : Type*} [TopologicalSpace Q] [CompactSpace Q] [SecondCountableTopology Q]
  [MeasurableSpace Q] [OpensMeasurableSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {μ : Measure Q} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Continuously perturb a field by a factorization through a fixed finite-dimensional space. -/
noncomputable def finiteRankPerturbedField (i : V →L[ℂ] E)
    (J : C(Q, E →L[ℂ] V)) (T : C(Q, E →L[ℂ] E)) : C(Q, E →L[ℂ] E) :=
  ⟨fun q => T q + i.comp (J q), T.continuous.add (continuous_const.clm_comp J.continuous)⟩

/-- A fiber spectral zero separated from all other perturbed fiber spectral values
gives a nonzero nullvector of the global multiplication operator. -/
theorem exists_nonzero_fiberwise_kernel_of_finiteRank_gap (i : V →L[ℂ] E)
    (hi : Function.Injective i) (J : C(Q, E →L[ℂ] V)) (T : C(Q, E →L[ℂ] E))
    (q₀ : Q) (R : ℝ) (hR : 0 < R)
    (hD : ∀ q z, z ∈ Metric.closedBall (0 : ℂ) R → IsUnit (T q - algebraMap ℂ _ z))
    (hGap : ∀ q z, z ∈ Metric.closedBall (0 : ℂ) R → z ≠ 0 →
      z ∉ spectrum ℂ (T q + i.comp (J q)))
    (hZero : (0 : ℂ) ∈ spectrum ℂ (T q₀ + i.comp (J q₀))) :
    ∃ f : Lp E 2 μ, f ≠ 0 ∧
      Klausen.fiberwiseMultiplication (finiteRankPerturbedField i J T) f = 0 := by
  have hT (q : Q) : IsUnit (T q) := by
    simpa only [map_zero, sub_zero] using hD q 0 (Metric.mem_closedBall_self hR.le)
  let P : C(Q, V →L[ℂ] E) :=
    ⟨fun q => (Ring.inverse (T q)).comp i, continuous_resolvent_comp i T hT⟩
  let B : C(Q, V →L[ℂ] V) :=
    ⟨fun q => finiteFredholmOperator i (J q) (T q),
      continuous_const.add (J.continuous.clm_comp P.continuous)⟩
  have hSing : ∀ᶠ q in 𝓝 q₀, ¬ IsUnit (B q) :=
    eventually_singular_finiteFredholmOperator i J T q₀ R hR hD hGap hZero
  obtain ⟨U, hSub, hU, hqU⟩ := mem_nhds_iff.mp hSing
  refine Klausen.exists_nonzero_fiberwise_kernel_of_transfer (finiteRankPerturbedField i J T)
    B P hU ⟨q₀, hqU⟩ hSub ?_ ?_
  · intro q _ u v huv
    have hLeft (x : E) : T q (Ring.inverse (T q) x) = x :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel (T q) (hT q)) x
    apply hi
    change Ring.inverse (T q) (i u) = Ring.inverse (T q) (i v) at huv
    rw [← hLeft (i u), ← hLeft (i v), huv]
  · intro q _ v hv
    exact add_comp_lift_kernel i (J q) (T q) (hT q) hv

end BochnerKernel

end KlausenLattice
