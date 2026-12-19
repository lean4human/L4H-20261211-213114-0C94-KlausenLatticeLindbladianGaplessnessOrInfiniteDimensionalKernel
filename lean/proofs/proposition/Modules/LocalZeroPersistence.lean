import Mathlib

open Set Filter Metric
open scoped Topology

namespace KlausenLattice

/-- For a continuous family of holomorphic determinants, a zero at the center
cannot disappear locally if the rest of a fixed closed disk is zero-free. -/
theorem eventual_zero_of_punctured_disk_nonzero {Q : Type*} [TopologicalSpace Q]
    (f : Q → ℂ → ℂ) (q₀ : Q) (R : ℝ) (hR : 0 < R)
    (hc : Continuous (Function.uncurry f))
    (hd : ∀ q, DifferentiableOn ℂ (f q) (ball 0 R))
    (hGap : ∀ q z, z ∈ closedBall 0 R → z ≠ 0 → f q z ≠ 0)
    (h0 : f q₀ 0 = 0) :
    ∀ᶠ q in 𝓝 q₀, f q 0 = 0 := by
  let S := sphere (0 : ℂ) R
  have hCompact : IsCompact S := isCompact_sphere _ _
  have hNonempty : S.Nonempty := ⟨(R : ℂ), by simp [S, abs_of_pos hR]⟩
  have hNorm : Continuous (fun z => ‖f q₀ z‖) :=
    (hc.comp (continuous_const.prodMk continuous_id)).norm
  obtain ⟨w, hw, hMin⟩ := hCompact.exists_isMinOn hNonempty hNorm.continuousOn
  let c := ‖f q₀ w‖ / 2
  have hw0 : w ≠ 0 := by
    intro h
    subst w
    have : (0 : ℂ) ∈ sphere (0 : ℂ) R := hw
    simp at this
    exact hR.ne' this.symm
  have hcPos : 0 < c := div_pos
    (norm_pos_iff.mpr (hGap q₀ w (sphere_subset_closedBall hw) hw0)) (by norm_num)
  have hOpen : IsOpen {p : Q × ℂ | c < ‖f p.1 p.2‖} := isOpen_lt continuous_const hc.norm
  have hContain : ({q₀} : Set Q) ×ˢ S ⊆ {p : Q × ℂ | c < ‖f p.1 p.2‖} := by
    rintro ⟨q, z⟩ ⟨hq, hz⟩
    simp only [mem_singleton_iff] at hq
    subst q
    have he : ‖f q₀ w‖ ≤ ‖f q₀ z‖ := hMin hz
    change c < ‖f q₀ z‖
    dsimp [c] at *
    linarith
  obtain ⟨A, B, hAopen, _, hA, hB, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hCompact hOpen hContain
  have hqA : q₀ ∈ A := hA (by simp)
  have hSmall : ∀ᶠ q in 𝓝 q₀, ‖f q 0‖ < c := by
    have h : Continuous (fun q => ‖f q 0‖) :=
      (hc.comp (continuous_id.prodMk continuous_const)).norm
    exact h.continuousAt.eventually_lt continuousAt_const (by simpa [h0] using hcPos)
  filter_upwards [hAopen.mem_nhds hqA, hSmall] with q hq hqSmall
  by_contra hx
  have hnz (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : f q z ≠ 0 := by
    by_cases he : z = 0
    · simpa [he] using hx
    · exact hGap q z hz he
  have hContQ : Continuous (f q) := hc.comp (continuous_const.prodMk continuous_id)
  have hInv : DiffContOnCl ℂ (fun z => (f q z)⁻¹) (ball (0 : ℂ) R) := by
    constructor
    · intro z hz
      exact ((hd q z hz).inv (hnz z (ball_subset_closedBall hz)))
    · rw [closure_ball _ hR.ne']
      exact hContQ.continuousOn.inv₀ hnz
  have hBound (z : ℂ) (hz : z ∈ frontier (ball (0 : ℂ) R)) :
      ‖(f q z)⁻¹‖ ≤ c⁻¹ := by
    rw [frontier_ball _ (ne_of_gt hR)] at hz
    have he : c < ‖f q z‖ := hprod (show (q, z) ∈ A ×ˢ B from ⟨hq, hB hz⟩)
    rw [norm_inv]
    exact inv_le_inv₀ (hcPos.trans he) hcPos |>.mpr he.le
  have hcenter := Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_ball hInv hBound (subset_closure (mem_ball_self hR))
  rw [norm_inv] at hcenter
  exact (not_le_of_gt hqSmall)
    ((inv_le_inv₀ (norm_pos_iff.mpr hx) hcPos).mp hcenter)


end KlausenLattice
