import FiberMultiplication

open MeasureTheory Filter
open scoped ENNReal Topology Ring

namespace Klausen

section FiniteSection

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A continuous finite-dimensional field that is singular on a nonempty open set
has a locally continuous nonvanishing nullvector at a point of maximal rank. -/
theorem exists_continuousOn_kernel_section (B : C(X, V →L[ℂ] V))
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (hSing : ∀ x ∈ U, ¬ IsUnit (B x)) :
    ∃ (O : Set X) (x₀ : X) (v : X → V),
      IsOpen O ∧ O ⊆ U ∧ x₀ ∈ O ∧ ContinuousOn v O ∧ v x₀ ≠ 0 ∧
        ∀ x ∈ O, B x (v x) = 0 := by
  classical
  let r (x : X) := Module.finrank ℂ (B x).toLinearMap.range
  let P (k : ℕ) := ∃ x ∈ U, r x = k
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨x₀, hx₀, hxmax⟩ := Nat.findGreatest_spec (P := P)
    ((B x₁).toLinearMap.finrank_range_le) (show P (r x₁) from ⟨x₁, hx₁, rfl⟩)
  have hr (x : X) (hx : x ∈ U) : r x ≤ r x₀ :=
    hxmax ▸ Nat.le_findGreatest (P := P) ((B x).toLinearMap.finrank_range_le)
      (show P (r x) from ⟨x, hx, rfl⟩)
  let W := (B x₀).toLinearMap.range
  let Q := W.orthogonalProjectionOnto
  let A₀ := (B x₀).toLinearMap.rangeRestrict
  obtain ⟨s, hs⟩ := A₀.exists_rightInverse_of_surjective (B x₀).toLinearMap.range_rangeRestrict
  let S := s.toContinuousLinearMap
  let M (x : X) : W →L[ℂ] W := Q.comp ((B x).comp S)
  have hM : Continuous M :=
    ((ContinuousLinearMap.compL ℂ W V W Q).continuous).comp
      (((ContinuousLinearMap.compL ℂ W V V).flip S).continuous.comp B.continuous)
  have hM₀ : M x₀ = 1 := by
    apply ContinuousLinearMap.ext
    intro w
    have h := LinearMap.congr_fun hs w
    have h' : B x₀ (S w) = (w : V) := congrArg Subtype.val h
    change Q (B x₀ (S w)) = w
    rw [h']
    exact W.orthogonalProjectionOnto_mem_subspace_eq_self w
  have hzero : (B x₀).toLinearMap.ker ≠ ⊥ := by
    intro h
    have hinj := LinearMap.ker_eq_bot.mp h
    exact hSing x₀ hx₀ (ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)
  obtain ⟨v₀, hvker, hv₀⟩ : ∃ v ∈ (B x₀).toLinearMap.ker, v ≠ 0 := by
    by_contra! h
    apply hzero
    exact le_antisymm (fun x hx => (Submodule.mem_bot ℂ).mpr (h x hx)) bot_le
  have hvB : B x₀ v₀ = 0 := hvker
  let O := U ∩ M ⁻¹' {m | IsUnit m}
  have hUnits : IsOpen {f : W →L[ℂ] W | IsUnit f} := Units.isOpen (R := W →L[ℂ] W)
  have hO : IsOpen O := hU.inter (hUnits.preimage hM)
  have hxO : x₀ ∈ O := ⟨hx₀, by
    change IsUnit (M x₀)
    rw [hM₀]
    exact isUnit_one⟩
  let Mi (x : X) := Ring.inverse (M x)
  have hMi : ContinuousOn Mi O := by
    intro x hx
    have hx' : IsUnit (M x) := hx.2
    have hinv : ContinuousAt Ring.inverse (↑hx'.unit : W →L[ℂ] W) :=
      NormedRing.inverse_continuousAt (R := W →L[ℂ] W) hx'.unit
    rw [hx'.unit_spec] at hinv
    exact hinv.comp_continuousWithinAt hM.continuousWithinAt
  have hsolve (x : X) (hx : x ∈ O) (w : W) : M x (Mi x w) = w := by
    have he := Ring.mul_inverse_cancel (M x) hx.2
    exact DFunLike.congr_fun he w
  let v (x : X) := v₀ - S (Mi x (Q (B x v₀)))
  have hvcont : ContinuousOn v O :=
    continuousOn_const.sub
      (S.continuous.comp_continuousOn
        (hMi.clm_apply (Q.continuous.comp (B.continuous.clm_apply continuous_const)).continuousOn))
  refine ⟨O, x₀, v, hO, Set.inter_subset_left, hxO, hvcont, ?_, ?_⟩
  · simpa [v, hvB] using hv₀
  · intro x hx
    let R := (B x).toLinearMap.range
    let q := Q.toLinearMap.domRestrict R
    have hsurj : Function.Surjective q := by
      intro w
      refine ⟨⟨B x (S (Mi x w)), LinearMap.mem_range_self _ _⟩, ?_⟩
      exact hsolve x hx w
    have hdim : Module.finrank ℂ R = Module.finrank ℂ W :=
      (hr x hx.1).antisymm (LinearMap.finrank_le_finrank_of_surjective hsurj)
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
    have hQv : Q (B x (v x)) = 0 := by
      simp only [v, map_sub]
      change Q (B x v₀) - M x (Mi x (Q (B x v₀))) = 0
      rw [hsolve x hx, sub_self]
    have hRv : (⟨B x (v x), LinearMap.mem_range_self _ _⟩ : R) = 0 :=
      hinj (by simp only [map_zero]; exact hQv)
    exact congrArg Subtype.val hRv

end FiniteSection


section L2Kernel

variable {X V E : Type*} [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A nonzero local continuous nullvector gives a nonzero nullvector of the
Bochner multiplication operator by truncation to a smaller open set. -/
theorem exists_nonzero_fiberwise_kernel_of_section (A : C(X, E →L[ℂ] E))
    {O : Set X} (hO : IsOpen O) {x₀ : X} (hx₀ : x₀ ∈ O)
    {v : X → E} (hv : ContinuousOn v O) (hv₀ : v x₀ ≠ 0)
    (hker : ∀ x ∈ O, A x (v x) = 0) :
    ∃ f : Lp E 2 μ, f ≠ 0 ∧ fiberwiseMultiplication A f = 0 := by
  classical
  have hAt := hv.continuousAt (hO.mem_nhds hx₀)
  let C := ‖v x₀‖ + 1
  have hUpper : ‖v x₀‖ < C := by dsimp [C]; linarith
  have hN : ∀ᶠ x in 𝓝 x₀, x ∈ O ∧ v x ≠ 0 ∧ ‖v x‖ < C := by
    have hmem : ∀ᶠ x in 𝓝 x₀, x ∈ O := hO.mem_nhds hx₀
    filter_upwards [hmem, hAt.eventually (isOpen_ne.mem_nhds hv₀),
      hAt.norm.eventually (isOpen_Iio.mem_nhds hUpper)] with x hx hne hbound
    exact ⟨hx, hne, hbound⟩
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp hN
  have hWO : W ⊆ O := fun x hx => (hWsub hx).1
  let w := W.indicator v
  have hw : MemLp w 2 μ :=
    MemLp.of_bound ((aestronglyMeasurable_indicator_iff hW.measurableSet).mpr
      ((hv.mono hWO).aestronglyMeasurable hW.measurableSet)) C
      (Eventually.of_forall fun x => by
        by_cases hx : x ∈ W
        · simpa [w, Set.indicator_of_mem hx] using (hWsub hx).2.2.le
        · simpa only [w, Set.indicator_of_notMem hx, norm_zero] using (norm_nonneg (v x₀)).trans hUpper.le)
  let f := hw.toLp w
  have hf : f =ᵐ[μ] w := hw.coeFn_toLp
  refine ⟨f, ?_, ?_⟩
  · intro hfzero
    have hf0 : ∀ᵐ x ∂μ, w x = 0 := by
      filter_upwards [hf, Lp.coeFn_zero E 2 μ] with x hfx hz
      rwa [hfzero, hz, Pi.zero_apply, eq_comm] at hfx
    have hNot : ∀ᵐ x ∂μ, x ∉ W := by
      filter_upwards [hf0] with x hx
      intro hxW'
      exact (hWsub hxW').2.1 (by simpa [w, Set.indicator_of_mem hxW'] using hx)
    have hNull : μ W = 0 := by simpa using ae_iff.mp hNot
    exact (ne_of_gt (hW.measure_pos μ ⟨x₀, hxW⟩)) hNull
  · apply Lp.ext
    filter_upwards [fiberwiseMultiplication_apply_ae A f, hf, Lp.coeFn_zero E 2 μ]
      with x hAx hfx hz
    rw [hAx, hfx, hz, Pi.zero_apply]
    by_cases hx : x ∈ W
    · simpa [w, Set.indicator_of_mem hx] using hker x (hWO hx)
    · simp [w, Set.indicator_of_notMem hx]

/-- A continuous injective transfer of local solutions from a singular
finite-dimensional field yields a nonzero global Bochner nullvector. -/
theorem exists_nonzero_fiberwise_kernel_of_transfer (A : C(X, E →L[ℂ] E))
    (B : C(X, V →L[ℂ] V)) (J : C(X, V →L[ℂ] E)) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hSing : ∀ x ∈ U, ¬ IsUnit (B x))
    (hJ : ∀ x ∈ U, Function.Injective (J x))
    (hTransfer : ∀ x ∈ U, ∀ v : V, B x v = 0 → A x (J x v) = 0) :
    ∃ f : Lp E 2 μ, f ≠ 0 ∧ fiberwiseMultiplication A f = 0 := by
  obtain ⟨O, x₀, v, hO, hsub, hx, hv, hv₀, hker⟩ :=
    exists_continuousOn_kernel_section B hU hne hSing
  apply exists_nonzero_fiberwise_kernel_of_section A hO hx (J.continuous.continuousOn.clm_apply hv)
  · exact fun h => hv₀ (hJ x₀ (hsub hx) (by simpa using h))
  · exact fun x hx' => hTransfer x (hsub hx') _ (hker x hx')

/-- A field of singular finite-dimensional operators has a nonzero L²
kernel if it is singular on a nonempty open set. -/
theorem exists_nonzero_fiberwise_kernel (B : C(X, V →L[ℂ] V)) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hSing : ∀ x ∈ U, ¬ IsUnit (B x)) :
    ∃ f : Lp V 2 μ, f ≠ 0 ∧ fiberwiseMultiplication B f = 0 := by
  obtain ⟨O, x₀, v, hO, _, hx, hv, hv₀, hker⟩ :=
    exists_continuousOn_kernel_section B hU hne hSing
  exact exists_nonzero_fiberwise_kernel_of_section B hO hx hv hv₀ hker

end L2Kernel

end Klausen
