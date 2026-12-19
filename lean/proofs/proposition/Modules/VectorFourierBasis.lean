import Mathlib

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KlausenLattice

variable {X E ι κ : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private noncomputable def lift (u : Lp ℂ 2 μ) (v : E) : Lp E 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLp u

omit [CompleteSpace E] in
private theorem lift_eq_ae (u : Lp ℂ 2 μ) (v : E) :
    ∀ᵐ x ∂μ, lift u v x = u x • v :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp u

omit [CompleteSpace E] in
private theorem inner_lift (u : Lp ℂ 2 μ) (v : E) (g : Lp E 2 μ) :
    ⟪lift u v, g⟫_ℂ = ⟪u, (innerSL ℂ v).compLp g⟫_ℂ := by
  simp only [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_eq_ae u v, (innerSL ℂ v).coeFn_compLp g] with x hx hy
  rw [hx, hy, inner_smul_left, RCLike.inner_apply', innerSL_apply_apply]

omit [CompleteSpace E] in
theorem orthonormal_lift_basis (H : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (G : HilbertBasis κ ℂ E) : Orthonormal ℂ (fun a : ι × κ => lift (H a.1) (G a.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [inner_lift]
  have he : (innerSL ℂ (G a.2)).compLp (lift (H b.1) (G b.2)) =
      ⟪G a.2, G b.2⟫_ℂ • H b.1 := by
    apply Lp.ext
    filter_upwards [lift_eq_ae (H b.1) (G b.2),
      (innerSL ℂ (G a.2)).coeFn_compLp (lift (H b.1) (G b.2)),
      Lp.coeFn_smul ⟪G a.2,G b.2⟫_ℂ (H b.1)] with x hx hy hz
    rw [hy, hx, hz, innerSL_apply_apply, inner_smul_right]
    exact mul_comm _ _
  rw [he, inner_smul_right, orthonormal_iff_ite.mp G.orthonormal, orthonormal_iff_ite.mp H.orthonormal]
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  by_cases h₁ : a₁=b₁ <;> by_cases h₂ : a₂=b₂ <;> simp [h₁,h₂]

omit [CompleteSpace E] in
private theorem lift_basis_orthogonal_eq_bot [Countable κ]
    (H : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (G : HilbertBasis κ ℂ E) :
    (Submodule.span ℂ (Set.range (fun a : ι × κ => lift (H a.1) (G a.2))))ᗮ = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro g hg
  rw [Submodule.mem_bot]
  have horth (i : ι) (j : κ) : ⟪H i, (innerSL ℂ (G j)).compLp g⟫_ℂ = 0 := by
    rw [← inner_lift]
    apply (Submodule.mem_orthogonal _ _).mp hg
    exact Submodule.subset_span ⟨(i,j), rfl⟩
  have hscalar (j : κ) : (innerSL ℂ (G j)).compLp g = 0 := by
    apply H.repr.injective
    apply lp.ext
    funext i
    simpa [H.repr_apply_apply] using horth i j
  have hcoord (j : κ) : ∀ᵐ x ∂μ, ⟪G j,g x⟫_ℂ = 0 := by
    have he := (innerSL ℂ (G j)).coeFn_compLp g
    rw [hscalar j] at he
    filter_upwards [he, Lp.coeFn_zero ℂ (2 : ℝ≥0∞) μ] with x hx hy
    rw [hy, innerSL_apply_apply] at hx
    exact hx.symm
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hcoord, Lp.coeFn_zero E (2 : ℝ≥0∞) μ] with x hx hz
  rw [hz]
  apply G.repr.injective
  apply lp.ext
  funext j
  simpa [G.repr_apply_apply] using hx j

/-- A countable Hilbert-space-valued L² has the product basis obtained
from any scalar L² Hilbert basis and the value space basis. -/
noncomputable def vectorL2Basis [Countable κ]
    (H : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (G : HilbertBasis κ ℂ E) :
    HilbertBasis (ι × κ) ℂ (Lp E 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_lift_basis H G)
    (lift_basis_orthogonal_eq_bot H G)

theorem vectorL2Basis_apply_ae [Countable κ] (H : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (G : HilbertBasis κ ℂ E) (i : ι) (j : κ) :
    ∀ᵐ x ∂μ, vectorL2Basis H G (i,j) x = H i x • G j := by
  have hb : vectorL2Basis H G (i,j) = lift (H i) (G j) :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_lift_basis H G)
      (lift_basis_orthogonal_eq_bot H G)) (i,j)
  rw [hb]
  exact lift_eq_ae (H i) (G j)



open scoped Topology

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev UnitCycle := AddCircle (1 : ℝ)

noncomputable abbrev unitCycleMeasure : Measure UnitCycle := AddCircle.haarAddCircle

noncomputable abbrev RelativeSpace := lp (fun _ : ℤ => ℂ) (2 : ENNReal)

noncomputable abbrev ProductSpace := lp (fun _ : ℤ × ℤ => ℂ) (2 : ENNReal)

noncomputable abbrev PartialFourierSpace := Lp RelativeSpace 2 unitCycleMeasure

private noncomputable def relativeBasis : HilbertBasis ℤ ℂ RelativeSpace :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

@[simp] private theorem relativeBasis_apply (m : ℤ) :
    relativeBasis m = lp.single 2 m 1 := by
  rw [← relativeBasis.repr_symm_single]
  apply relativeBasis.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Partial Fourier transform in the center coordinate, with normalized Haar measure. -/
noncomputable def partialFourier : ProductSpace ≃ₗᵢ[ℂ] PartialFourierSpace :=
  (vectorL2Basis (fourierBasis (T := 1)) relativeBasis).repr.symm

theorem partialFourier_single_ae (x m : ℤ) :
    ∀ᵐ q ∂unitCycleMeasure,
      partialFourier (lp.single 2 (x,m) 1) q =
        fourier x q • lp.single 2 m 1 := by
  have hBasis := (vectorL2Basis (fourierBasis (T := 1)) relativeBasis).repr_symm_single (x,m)
  change partialFourier (lp.single 2 (x,m) 1) = _ at hBasis
  rw [hBasis]
  filter_upwards [vectorL2Basis_apply_ae (fourierBasis (T := 1)) relativeBasis x m,
    coeFn_fourierLp (T := 1) 2 x] with q hq hval
  rw [hq, relativeBasis_apply]
  congr 1
  simpa only [coe_fourierBasis] using hval


end KlausenLattice
