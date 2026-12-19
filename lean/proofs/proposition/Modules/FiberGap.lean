import FiniteFredholmDeterminant
import GainFrameFactor
import LaurentFieldCoordinates
import LaurentConnectedZero
import LaurentSpectrumInclusion

open Set Metric
open scoped ENNReal

namespace KlausenLattice

private theorem mulField_spectrum (A : C(UnitCycle, RelativeSpace →L[ℂ] RelativeSpace)) :
    spectrum ℂ (multiplyField A) = ⋃ q, spectrum ℂ (A q) :=
  Klausen.spectrum_fiberwiseMultiplication (μ := unitCycleMeasure) A

private theorem kernel_when_laurent_resolvent
    (S : Finset ℤ) (b : ℤ → ℤ → ℤ → ℂ)
    (T : C(UnitCycle, RelativeSpace →L[ℂ] RelativeSpace)) (q₀ : UnitCycle)
    (ε : ℝ) (hε : 0 < ε)
    (hGap : ∀ q z, z ∈ spectrum ℂ (T q + gainField S b q) → ‖z‖ < ε → z = 0)
    (hZero : (0 : ℂ) ∈ spectrum ℂ (T q₀ + gainField S b q₀))
    (hLaurent : ∀ q, (0 : ℂ) ∉ spectrum ℂ (T q)) :
    ∃ f : PartialFourierSpace, f ≠ 0 ∧ multiplyField (T + gainField S b) f = 0 := by
  have hOpen : IsOpen (spectrum ℂ (multiplyField T))ᶜ := (spectrum.isClosed _).isOpen_compl
  have hT0 : (0 : ℂ) ∈ (spectrum ℂ (multiplyField T))ᶜ := by
    rw [mulField_spectrum]
    simpa only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] using hLaurent
  obtain ⟨δ, hδ, hsmall⟩ := Metric.isOpen_iff.mp hOpen 0 hT0
  let R : ℝ := min ε δ / 2
  have hR : 0 < R := div_pos (lt_min hε hδ) (by norm_num)
  have hRε : R < ε := by
    have h := min_le_left ε δ
    dsimp [R]
    linarith
  have hRδ : R < δ := by
    have h := min_le_right ε δ
    dsimp [R]
    linarith
  let i := gainInclusion S
  let J := gainReadField S (gainField S b)
  have hF (q : UnitCycle) : i.comp (J q) = gainField S b q :=
    (gainField_eq_comp S b q).symm
  have hD (q : UnitCycle) (z : ℂ) (hz : z ∈ closedBall 0 R) :
      IsUnit (T q - algebraMap ℂ _ z) := by
    have hzball : z ∈ ball (0 : ℂ) δ :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hRδ)
    have he := hsmall hzball
    rw [Set.mem_compl_iff, mulField_spectrum] at he
    have hr : z ∉ spectrum ℂ (T q) := fun h => he (Set.mem_iUnion.mpr ⟨q,h⟩)
    have hu : IsUnit (algebraMap ℂ (RelativeSpace →L[ℂ] RelativeSpace) z - T q) := by
      by_contra hn
      exact hr (spectrum.mem_iff.mpr hn)
    simpa only [neg_sub] using hu.neg
  have hG (q : UnitCycle) (z : ℂ) (hz : z ∈ closedBall 0 R) (hne : z ≠ 0) :
      z ∉ spectrum ℂ (T q + i.comp (J q)) := by
    rw [hF]
    intro hz'
    exact hne (hGap q z hz' ((mem_closedBall_zero_iff.mp hz).trans_lt hRε))
  have h0 : (0 : ℂ) ∈ spectrum ℂ (T q₀ + i.comp (J q₀)) := by rwa [hF]
  obtain ⟨f, hf, hk⟩ := exists_nonzero_fiberwise_kernel_of_finiteRank_gap (μ := unitCycleMeasure)
    i (gainInclusion_injective S) J T q₀ R hR hD hG h0
  refine ⟨f,hf,?_⟩
  have hField : finiteRankPerturbedField i J T = T + gainField S b := by
    apply ContinuousMap.ext
    intro q
    change T q + i.comp (J q) = T q + gainField S b q
    rw [hF]
  rw [← hField]
  exact hk

/-- Isolated zero spectral points of the perturbed Laurent field give global nullvectors. -/
theorem kernel_of_isolated_fiber_spectrum
    (r : ℕ) (a : ℤ → ℂ) (b : ℤ → ℤ → ℤ → ℂ)
    (ε : ℝ) (hε : 0 < ε)
    (hZero : (0 : ℂ) ∈ spectrum ℂ (multiplyField
      (laurentField (laurentOffsets r) a + gainField (laurentOffsets r) b)))
    (hGap : ∀ z, z ∈ spectrum ℂ (multiplyField
      (laurentField (laurentOffsets r) a + gainField (laurentOffsets r) b)) →
        ‖z‖ < ε → z = 0) :
    ∃ f : PartialFourierSpace, f ≠ 0 ∧ multiplyField
        (laurentField (laurentOffsets r) a + gainField (laurentOffsets r) b) f = 0 := by
  let S := laurentOffsets r
  let T := laurentField S a
  let F := gainField S b
  have hT (q : UnitCycle) : T q = relativeLaurent S (fieldCoefficient a q) :=
    laurentField_eq_relativeLaurent r a q
  have hPT (q : UnitCycle) : spectrum ℂ (T q) ⊆ spectrum ℂ (T q + F q) := by
    rw [hT]
    exact spectrum_relativeLaurent_subset_add_of_finite_input S (fieldCoefficient a q)
      (F q) S (fun f hf => gainField_apply_eq_zero_of_disjoint_support S b q f hf)
  have hA (q : UnitCycle) : (T+F) q = T q + F q := rfl
  have hLocal (q : UnitCycle) (z : ℂ) (hz : z ∈ spectrum ℂ (T q + F q))
      (hεz : ‖z‖ < ε) : z = 0 := by
    apply hGap z _ hεz
    change z ∈ spectrum ℂ (multiplyField (T+F))
    rw [mulField_spectrum]
    exact Set.mem_iUnion.mpr ⟨q,hA q ▸ hz⟩
  have h0 : (0 : ℂ) ∈ spectrum ℂ (multiplyField (T+F)) := hZero
  rw [mulField_spectrum] at h0
  obtain ⟨q₀,hq₀⟩ := Set.mem_iUnion.mp h0
  rw [hA] at hq₀
  by_cases hL : (0 : ℂ) ∈ ⋃ q, spectrum ℂ (T q)
  · have hRange : (0 : ℂ) ∈ ⋃ q, spectrum ℂ (relativeLaurent S (fieldCoefficient a q)) := by
      simpa only [hT] using hL
    have hLoc (q : UnitCycle) (z : ℂ)
        (hz : z ∈ spectrum ℂ (relativeLaurent S (fieldCoefficient a q))) (he : ‖z‖ < ε) :
        z = 0 := hLocal q z (hPT q (hT q ▸ hz)) he
    have hAll := relativeLaurent_eq_zero_of_spectral_gap S (fieldCoefficient a)
      (fun s _ => fieldCoefficient_continuous a s) hRange hε hLoc
    have hSum : T+F = F := by
      apply ContinuousMap.ext
      intro q
      change T q + F q = F q
      rw [hT, hAll, zero_add]
    change ∃ f : PartialFourierSpace, f ≠ 0 ∧ multiplyField (T+F) f = 0
    rw [hSum]
    exact exists_nonzero_fiberwise_kernel_of_gainField S b
  · have hLaurent (q : UnitCycle) : (0 : ℂ) ∉ spectrum ℂ (T q) :=
      fun hz => hL (Set.mem_iUnion.mpr ⟨q,hz⟩)
    exact kernel_when_laurent_resolvent S b T q₀ ε hε hLocal hq₀ hLaurent


end KlausenLattice
