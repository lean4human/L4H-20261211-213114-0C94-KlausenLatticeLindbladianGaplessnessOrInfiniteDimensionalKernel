import LaurentScalarSymbol

open MeasureTheory
open scoped ENNReal

namespace KlausenLattice

/-- If zero is in the joint spectrum and isolated from all other spectral values,
the continuous joint Laurent symbol vanishes throughout the two circles. -/
theorem relativeLaurentSymbol_eq_zero_of_spectral_gap
    (S : Finset ℤ) (a : UnitCycle → ℤ → ℂ)
    (ha : ∀ s ∈ S, Continuous (fun q => a q s))
    (hzero : (0 : ℂ) ∈ ⋃ q, spectrum ℂ (relativeLaurent S (a q)))
    {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ q z, z ∈ spectrum ℂ (relativeLaurent S (a q)) → ‖z‖ < ε → z = 0) :
    ∀ q θ, relativeLaurentSymbol S (a q) θ = 0 := by
  let f : UnitCycle × UnitCycle → ℂ := fun p =>
    relativeLaurentSymbol S (a p.1) p.2
  have hspec : (⋃ q, spectrum ℂ (relativeLaurent S (a q))) = Set.range f :=
    iUnion_spectrum_relativeLaurent S a
  rw [hspec] at hzero
  obtain ⟨p₀, hp₀⟩ := hzero
  have hnorm : IsConnected (Set.range (fun p => ‖f p‖)) :=
    isConnected_range (relativeLaurentSymbol_continuous_uncurry S a ha).norm
  have hnorm₀ : (0 : ℝ) ∈ Set.range (fun p => ‖f p‖) := ⟨p₀, by simp [hp₀]⟩
  intro q θ
  change f (q, θ) = 0
  by_contra hne
  have hpos : 0 < ‖f (q, θ)‖ := norm_pos_iff.mpr hne
  let v := min (ε / 2) (‖f (q, θ)‖ / 2)
  have hv_pos : 0 < v := lt_min (by linarith) (by linarith)
  have hv_small : v < ε := (min_le_left _ _).trans_lt (by linarith)
  have hv_le : v ≤ ‖f (q, θ)‖ := (min_le_right _ _).trans (by linarith)
  have hv : v ∈ Set.range (fun p => ‖f p‖) :=
    hnorm.Icc_subset hnorm₀ ⟨(q, θ), rfl⟩ ⟨hv_pos.le, hv_le⟩
  obtain ⟨p, hp⟩ := hv
  change ‖f p‖ = v at hp
  have hp_union : f p ∈ ⋃ q, spectrum ℂ (relativeLaurent S (a q)) := by
    rw [hspec]
    exact ⟨p, rfl⟩
  obtain ⟨q', hq'⟩ := Set.mem_iUnion.mp hp_union
  have hfp : f p = 0 := hgap q' (f p) hq' (hp.trans_lt hv_small)
  rw [hfp, norm_zero] at hp
  exact (ne_of_gt hv_pos) hp.symm

/-- Under a uniform punctured spectral gap, a zero in the union of the
Laurent fiber spectra forces every Laurent fiber to be the zero operator. -/
theorem relativeLaurent_eq_zero_of_spectral_gap
    (S : Finset ℤ) (a : UnitCycle → ℤ → ℂ)
    (ha : ∀ s ∈ S, Continuous (fun q => a q s))
    (hzero : (0 : ℂ) ∈ ⋃ q, spectrum ℂ (relativeLaurent S (a q)))
    {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ q z, z ∈ spectrum ℂ (relativeLaurent S (a q)) → ‖z‖ < ε → z = 0) :
    ∀ q, relativeLaurent S (a q) = 0 := by
  intro q
  have hsymbol := relativeLaurentSymbol_eq_zero_of_spectral_gap S a ha hzero hε hgap
  apply relativeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv.injective
  change relativeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv
    (relativeLaurent S (a q)) = relativeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv 0
  rw [relativeFourier_conj_laurent, map_zero]
  apply ContinuousLinearMap.ext
  intro u
  simp only [zero_apply]
  apply Lp.ext
  filter_upwards [scalarFourierMultiplication_apply_ae (relativeLaurentSymbol S (a q)) u,
    Lp.coeFn_zero ℂ (2 : ℝ≥0∞) unitCycleMeasure] with θ hu hθ
  simp only [hu, hsymbol q θ, zero_mul, hθ, Pi.zero_apply]

end KlausenLattice
