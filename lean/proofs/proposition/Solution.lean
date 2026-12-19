import Target
import FiberGap
import LindbladTranslation

open scoped ENNReal

open KlausenLattice

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro r g h ell hg hHerm hhBand hellBand hhShift hellShift t hEntry hZero
  by_cases hNearly : ∀ ε : ℝ, 0 < ε → ∃ z : ℂ,
      z ∈ spectrum ℂ t ∧ z ≠ 0 ∧ ‖z‖ < ε
  · exact Or.inl hNearly
  · right
    push Not at hNearly
    obtain ⟨ε, hε, hGap⟩ := hNearly
    change (∀ (ρ : LatticeSpace) x y,
      t ρ (x,y) = lindbladEntry g h ell (fun p => ρ p) x y) at hEntry
    have hFourier := fullFourier_lindblad r g h ell hHerm hhBand hellBand hhShift hellShift t hEntry
    let M := multiplyField (laurentField (laurentOffsets (2*r)) (laurentCoefficient g h ell) +
      gainField (laurentOffsets (2*r)) (jumpGainCoefficient r g ell))
    have hFT : fullFourier.conjStarAlgEquiv t = M := hFourier
    have hSpec : spectrum ℂ M = spectrum ℂ t := by
      rw [← hFT]
      exact AlgEquiv.spectrum_eq fullFourier.conjStarAlgEquiv.toAlgEquiv t
    have hZ : (0 : ℂ) ∈ spectrum ℂ M := by rwa [hSpec]
    have hG (z : ℂ) (hz : z ∈ spectrum ℂ M) (he : ‖z‖ < ε) : z = 0 := by
      by_contra hne
      rw [hSpec] at hz
      exact (not_lt_of_ge (hGap z hz hne)) he
    obtain ⟨f,hf,hK⟩ := kernel_of_isolated_fiber_spectrum (2*r)
      (laurentCoefficient g h ell) (jumpGainCoefficient r g ell) ε hε hZ hG
    have hKernel : LinearMap.ker t.toLinearMap ≠ ⊥ := by
      let u := fullFourier.symm f
      have hFu : fullFourier u = f := fullFourier.apply_symm_apply f
      have hu : u ≠ 0 := by
        intro e
        have he := congrArg fullFourier e
        rw [hFu, map_zero] at he
        exact hf he
      intro hbot
      apply hu
      apply (Submodule.mem_bot ℂ).mp
      rw [← hbot, LinearMap.mem_ker]
      change t u = 0
      have hk' : M f = 0 := hK
      have hval : fullFourier (t u) = M f := by
        rw [← hFT, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      rw [hk'] at hval
      exact fullFourier.injective (by simpa using hval)
    exact not_finiteDimensional_ker_of_commutes t
      (commutes_diagonalShift_of_lindbladEntry g h ell hhShift hellShift t hEntry) hKernel
