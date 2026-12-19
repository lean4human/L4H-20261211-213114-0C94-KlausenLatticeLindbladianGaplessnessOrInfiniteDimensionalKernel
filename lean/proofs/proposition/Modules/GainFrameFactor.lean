import LindbladFibers
import FiberKernelSection

open scoped ENNReal BigOperators

namespace KlausenLattice

/-- Embed the coordinates of a finite set into the relative-coordinate space. -/
noncomputable def gainInclusion (S : Finset ℤ) :
    EuclideanSpace ℂ S →L[ℂ] RelativeSpace :=
  ∑ m : S,
    (ContinuousLinearMap.toSpanSingleton ℂ (lp.single 2 (m : ℤ) 1 : RelativeSpace)).comp
      (EuclideanSpace.proj m)

/-- Read a finite set of relative coordinates. -/
noncomputable def gainRead (S : Finset ℤ) :
    RelativeSpace →L[ℂ] EuclideanSpace ℂ S :=
  ∑ m : S,
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single m 1)).comp
      (lp.evalCLM ℂ _ 2 (m : ℤ))

@[simp] theorem gainInclusion_apply_mem (S : Finset ℤ) (v : EuclideanSpace ℂ S) (k : S) :
    gainInclusion S v (k : ℤ) = v.ofLp k := by
  change (lp.evalCLM ℂ _ 2 (k : ℤ)) (gainInclusion S v) = v.ofLp k
  rw [gainInclusion, sum_apply, map_sum, Finset.sum_eq_single k]
  · simp [EuclideanSpace.proj, lp.evalCLM]
  · intro m _ hne
    have hmk : (k : ℤ) ≠ (m : ℤ) := fun h => hne (Subtype.ext h.symm)
    simp [lp.evalCLM, hmk]
  · simp

theorem gainInclusion_apply_notMem (S : Finset ℤ) (v : EuclideanSpace ℂ S)
    {k : ℤ} (hk : k ∉ S) : gainInclusion S v k = 0 := by
  change (lp.evalCLM ℂ _ 2 k) (gainInclusion S v) = 0
  rw [gainInclusion, sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro m _
  have hmk : k ≠ (m : ℤ) := fun h => hk (h.symm ▸ m.property)
  simp [lp.evalCLM, hmk]

@[simp] theorem gainRead_apply (S : Finset ℤ) (f : RelativeSpace) (k : S) :
    (gainRead S f).ofLp k = f (k : ℤ) := by
  change (EuclideanSpace.proj k) (gainRead S f) = f (k : ℤ)
  rw [gainRead, sum_apply, map_sum, Finset.sum_eq_single k]
  · simp [EuclideanSpace.proj, EuclideanSpace.single, lp.evalCLM]
  · intro m _ hne
    simp [EuclideanSpace.proj, EuclideanSpace.single, Ne.symm hne]
  · simp

theorem gainRead_comp_gainInclusion (S : Finset ℤ) :
    (gainRead S).comp (gainInclusion S) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply WithLp.ofLp_injective 2
  funext k
  change (gainRead S (gainInclusion S v)).ofLp k = v.ofLp k
  rw [gainRead_apply, gainInclusion_apply_mem]

theorem gainInclusion_injective (S : Finset ℤ) : Function.Injective (gainInclusion S) := by
  intro v w h
  have hLeft (x : EuclideanSpace ℂ S) : gainRead S (gainInclusion S x) = x :=
    DFunLike.congr_fun (gainRead_comp_gainInclusion S) x
  exact (hLeft v).symm.trans ((congrArg (gainRead S) h).trans (hLeft w))

/-- Reading and re-embedding fixes every vector supported in the finite set. -/
theorem gainInclusion_gainRead_eq_of_support (S : Finset ℤ) (f : RelativeSpace)
    (hf : ∀ k ∉ S, f k = 0) : gainInclusion S (gainRead S f) = f := by
  apply lp.ext
  funext k
  by_cases hk : k ∈ S
  · exact (gainInclusion_apply_mem S (gainRead S f) ⟨k, hk⟩).trans
      (gainRead_apply S f ⟨k, hk⟩)
  · exact (gainInclusion_apply_notMem S (gainRead S f) hk).trans (hf k hk).symm

/-- Read the output of a continuous field supported on finitely many coordinates. -/
noncomputable def gainReadField {X : Type*} [TopologicalSpace X] (S : Finset ℤ)
    (A : C(X, RelativeSpace →L[ℂ] RelativeSpace)) :
    C(X, RelativeSpace →L[ℂ] EuclideanSpace ℂ S) :=
  ⟨fun x => (gainRead S).comp (A x), continuous_const.clm_comp A.continuous⟩

theorem gainInclusion_comp_gainReadField {X : Type*} [TopologicalSpace X] (S : Finset ℤ)
    (A : C(X, RelativeSpace →L[ℂ] RelativeSpace))
    (hA : ∀ x u k, k ∉ S → A x u k = 0) (x : X) :
    (gainInclusion S).comp (gainReadField S A x) = A x := by
  apply ContinuousLinearMap.ext
  intro u
  exact gainInclusion_gainRead_eq_of_support S (A x u) (fun k hk => hA x u k hk)


/-- A summand of the gain has only one possible nonzero output coordinate. -/
theorem jumpField_apply_off_output (d m n : ℤ) (q : UnitCycle) (u : RelativeSpace)
    {k : ℤ} (hkm : k ≠ m) : jumpField d m n q u k = 0 := by
  change ((fourier (-d) q • relativeUnit m n) u) k = 0
  simp [relativeUnit_apply, hkm]

/-- A gain summand kills vectors vanishing at its input coordinate. -/
theorem jumpField_apply_eq_zero_of_input (d m n : ℤ) (q : UnitCycle) (u : RelativeSpace)
    (hu : u n = 0) : jumpField d m n q u = 0 := by
  change (fourier (-d) q • relativeUnit m n) u = 0
  simp [relativeUnit_apply, hu]

theorem gainField_apply_off_support (S : Finset ℤ) (b : ℤ → ℤ → ℤ → ℂ)
    (q : UnitCycle) (u : RelativeSpace) {k : ℤ} (hk : k ∉ S) :
    gainField S b q u k = 0 := by
  simp only [gainField, ContinuousMap.sum_apply, ContinuousMap.smul_apply, sum_apply, smul_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n _
  have hkm : k ≠ m := fun he => hk (by simpa only [he] using hm)
  rw [jumpField_apply_off_output d m n q u hkm, mul_zero]

/-- The full gain field factors through the finite relative coordinates. -/
theorem gainField_eq_comp (S : Finset ℤ) (b : ℤ → ℤ → ℤ → ℂ) (q : UnitCycle) :
    gainField S b q = (gainInclusion S).comp (gainReadField S (gainField S b) q) :=
  (gainInclusion_comp_gainReadField S (gainField S b)
    (fun q u _k hk => gainField_apply_off_support S b q u hk) q).symm

/-- The gain field is zero on vectors supported outside its finite set of inputs. -/
theorem gainField_apply_eq_zero_of_disjoint_support (S : Finset ℤ) (b : ℤ → ℤ → ℤ → ℂ)
    (q : UnitCycle) (u : RelativeSpace) (hu : ∀ k ∈ S, u k = 0) :
    gainField S b q u = 0 := by
  simp only [gainField, ContinuousMap.sum_apply, ContinuousMap.smul_apply, sum_apply, smul_apply]
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro m _
  apply Finset.sum_eq_zero
  intro n hn
  rw [jumpField_apply_eq_zero_of_input d m n q u (hu n hn), smul_zero]


/-- Any finite gain field has a nonzero Bochner nullvector supported outside
its finite set of relative coordinates. -/
theorem exists_nonzero_fiberwise_kernel_of_gainField (S : Finset ℤ)
    (b : ℤ → ℤ → ℤ → ℂ) :
    ∃ f : PartialFourierSpace, f ≠ 0 ∧
      Klausen.fiberwiseMultiplication (gainField S b) f = 0 := by
  obtain ⟨n, hn⟩ := S.exists_notMem
  let J : C(UnitCycle, ℂ →L[ℂ] RelativeSpace) :=
    ContinuousMap.const _ (ContinuousLinearMap.toSpanSingleton ℂ (lp.single 2 n 1))
  refine Klausen.exists_nonzero_fiberwise_kernel_of_transfer
    (gainField S b) (0 : C(UnitCycle, ℂ →L[ℂ] ℂ)) J isOpen_univ
    ⟨0, Set.mem_univ _⟩ ?_ ?_ ?_
  · intro q _
    change ¬ IsUnit (0 : ℂ →L[ℂ] ℂ)
    exact not_isUnit_zero
  · intro q _ c e h
    have he := congrArg (fun u : RelativeSpace => u n) h
    change (c • (lp.single 2 n 1 : RelativeSpace)) n =
      (e • (lp.single 2 n 1 : RelativeSpace)) n at he
    simpa using he
  · intro q _ c _
    apply gainField_apply_eq_zero_of_disjoint_support
    intro k hk
    have hkn : k ≠ n := fun h => hn (by simpa only [h] using hk)
    change (c • (lp.single 2 n 1 : RelativeSpace)) k = 0
    simp [hkn]

end KlausenLattice
