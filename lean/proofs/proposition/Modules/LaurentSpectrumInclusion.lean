import LaurentScalarSymbol

open scoped ENNReal BigOperators Topology

namespace KlausenLattice

private theorem relativeShift_norm (s : ℤ) (f : RelativeSpace) :
    ‖relativeShift s f‖ = ‖f‖ :=
  (lpPullback (Equiv.addRight s)).norm_map f

private theorem relativeShift_commute (s t : ℤ) :
    Commute (relativeShift s) (relativeShift t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext m
  change f (m+s+t) = f (m+t+s)
  rw [add_right_comm]

private theorem star_relativeShift (s : ℤ) : star (relativeShift s) = relativeShift (-s) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  let e := lpPullback (Equiv.addRight s)
  change ContinuousLinearMap.adjoint (e : RelativeSpace →L[ℂ] RelativeSpace) = _
  rw [e.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext m
  change f (m-s) = f (m + -s)
  rw [sub_eq_add_neg]

private theorem relativeLaurent_commute_shift (S : Finset ℤ) (a : ℤ → ℂ) (s : ℤ) :
    Commute (relativeLaurent S a) (relativeShift s) :=
  Commute.sum_left _ _ _ (fun t _ => (relativeShift_commute t s).smul_left (a t))

private theorem relativeLaurent_isStarNormal (S : Finset ℤ) (a : ℤ → ℂ) :
    IsStarNormal (relativeLaurent S a) := by
  constructor
  rw [relativeLaurent, star_sum S (fun s : ℤ => a s • relativeShift s)]
  simp_rw [star_smul, star_relativeShift]
  apply Commute.sum_left
  intro s _
  apply Commute.sum_right
  intro t _
  exact ((relativeShift_commute (-s) t).smul_left (star (a s))).smul_right (a t)

private theorem scalar_sub_laurent_normal (S : Finset ℤ) (a : ℤ → ℂ) (z : ℂ) :
    IsStarNormal ((algebraMap ℂ (RelativeSpace →L[ℂ] RelativeSpace)) z - relativeLaurent S a) := by
  let _ := relativeLaurent_isStarNormal S a
  have hscalar : IsStarNormal ((algebraMap ℂ (RelativeSpace →L[ℂ] RelativeSpace)) z) := by
    rw [Algebra.algebraMap_eq_smul_one]
    infer_instance
  let _ := hscalar
  exact Commute.isStarNormal_sub (Algebra.commutes z (star (relativeLaurent S a)))

private theorem translated_finite_support (R W : Finset ℤ) (f : RelativeSpace)
    (hf : ∀ m ∉ W, f m = 0) : ∃ s : ℤ, ∀ m ∈ R, relativeShift s f m = 0 := by
  obtain ⟨upper, hUpper⟩ := R.finite_toSet.bddAbove
  obtain ⟨lower, hLower⟩ := W.finite_toSet.bddBelow
  refine ⟨lower-upper-1, ?_⟩
  intro m hm
  rw [relativeShift_apply]
  apply hf
  intro ht
  have hm' := hUpper (show m ∈ (R : Set ℤ) from hm)
  have ht' := hLower (show m+(lower-upper-1) ∈ (W : Set ℤ) from ht)
  omega

/-- A perturbation depending on finitely many relative coordinates preserves
every spectral point of the unperturbed Laurent operator. -/
theorem spectrum_relativeLaurent_subset_add_of_finite_input
    (S : Finset ℤ) (a : ℤ → ℂ) (F : RelativeSpace →L[ℂ] RelativeSpace)
    (R : Finset ℤ) (hF : ∀ f : RelativeSpace, (∀ m ∈ R, f m = 0) → F f = 0) :
    spectrum ℂ (relativeLaurent S a) ⊆ spectrum ℂ (relativeLaurent S a + F) := by
  intro z hz
  rw [spectrum.mem_iff] at hz ⊢
  intro hInvertible
  let T := relativeLaurent S a
  let A := (algebraMap ℂ (RelativeSpace →L[ℂ] RelativeSpace)) z - T
  let B := (algebraMap ℂ (RelativeSpace →L[ℂ] RelativeSpace)) z - (T + F)
  obtain ⟨U, hU⟩ : IsUnit B := hInvertible
  let V : RelativeSpace →L[ℂ] RelativeSpace := ↑U⁻¹
  have hVB : V * B = 1 := by
    rw [← hU]
    exact Units.inv_mul U
  have hBound (f : RelativeSpace) : ‖f‖ ≤ ‖V‖ * ‖B f‖ := by
    have he : V (B f) = f := congrArg (fun G : RelativeSpace →L[ℂ] RelativeSpace => G f) hVB
    simpa only [he] using V.le_opNorm (B f)
  have hFinite (W : Finset ℤ) (f : RelativeSpace) (hf : ∀ m ∉ W, f m = 0) :
      ‖f‖ ≤ ‖V‖ * ‖A f‖ := by
    obtain ⟨s, hs⟩ := translated_finite_support R W f hf
    have hzero := hF (relativeShift s f) hs
    have hBA : B (relativeShift s f) = A (relativeShift s f) := by
      simp [A, B, hzero]
    have hComm : Commute A (relativeShift s) := by
      exact Commute.sub_left (Algebra.commutes z _) (relativeLaurent_commute_shift S a s)
    have hEq : A (relativeShift s f) = relativeShift s (A f) :=
      congrArg (fun G : RelativeSpace →L[ℂ] RelativeSpace => G f) hComm.eq
    simpa only [hBA, hEq, relativeShift_norm] using hBound (relativeShift s f)
  have hAll (f : RelativeSpace) : ‖f‖ ≤ ‖V‖ * ‖A f‖ := by
    let trunc (W : Finset ℤ) : RelativeSpace := ∑ j ∈ W, lp.single 2 j (f j)
    have hLim : Filter.Tendsto trunc Filter.atTop (𝓝 f) :=
      lp.hasSum_single (by simp) f
    have hpoint (W : Finset ℤ) : ‖trunc W‖ ≤ ‖V‖ * ‖A (trunc W)‖ := by
      apply hFinite W
      intro m hm
      simp only [trunc, lp.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j hj => lp.single_apply_ne _ _ _ (fun h => hm (h ▸ hj))
    exact le_of_tendsto_of_tendsto'
      (continuous_norm.continuousAt.tendsto.comp hLim)
      (((continuous_const.mul (continuous_norm.comp A.continuous)).continuousAt.tendsto).comp hLim)
      hpoint
  have hAnti : AntilipschitzWith ‖V‖₊ A := by
    apply AntilipschitzWith.of_le_mul_dist
    intro f g
    simpa only [dist_eq_norm, coe_nnnorm, map_sub] using hAll (f-g)
  have hKer : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr hAnti.injective
  have hNormal : IsStarNormal A := scalar_sub_laurent_normal S a z
  let _ : CompleteSpace A.range := hAnti.completeSpace_range_clm
  have hRange : A.range = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp
      ((ContinuousLinearMap.IsStarNormal.orthogonal_range hNormal).trans hKer)
  exact hz (ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hAnti.injective, LinearMap.range_eq_top.mp hRange⟩)

end KlausenLattice
