import RelativeCoordinates
import FiberMultiplication

open MeasureTheory
open scoped ENNReal

namespace KlausenLattice

noncomputable def productShift (d s : ℤ) : ProductSpace →L[ℂ] ProductSpace :=
  (lpPullback (Equiv.addRight (d,s))).toContinuousLinearEquiv.toContinuousLinearMap

noncomputable def relativeShift (s : ℤ) : RelativeSpace →L[ℂ] RelativeSpace :=
  (lpPullback (Equiv.addRight s)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem productShift_apply (d s x m : ℤ) (f : ProductSpace) :
    productShift d s f (x,m) = f (x+d,m+s) := rfl

@[simp] theorem relativeShift_apply (s m : ℤ) (f : RelativeSpace) :
    relativeShift s f m = f (m+s) := rfl

theorem productShift_single (d s a b : ℤ) (c : ℂ) :
    productShift d s (lp.single 2 (a,b) c) = lp.single 2 (a-d,b-s) c :=
  lpPullback_single (Equiv.addRight (d,s)) (a,b) c

theorem relativeShift_single (s b : ℤ) (c : ℂ) :
    relativeShift s (lp.single 2 b c) = lp.single 2 (b-s) c :=
  lpPullback_single (Equiv.addRight s) b c

noncomputable def shiftField (d s : ℤ) : C(UnitCycle, RelativeSpace →L[ℂ] RelativeSpace) :=
  ⟨fun q => fourier (-d) q • relativeShift s, (fourier (-d)).continuous.smul continuous_const⟩

/-- Positive Fourier characters send pullback by a center shift d to
multiplication by the character of -d, retaining the relative shift. -/
theorem partialFourier_productShift (d s : ℤ) :
    partialFourier.toContinuousLinearEquiv.toContinuousLinearMap ∘L productShift d s =
      (Klausen.fiberwiseMultiplication (μ := unitCycleMeasure) (p := 2) (shiftField d s))
      ∘L partialFourier.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply lp.ext_continuousLinearMap (by simp)
  rintro ⟨a,b⟩
  apply ContinuousLinearMap.ext
  intro c
  change partialFourier (productShift d s (lp.single 2 (a,b) c)) =
    Klausen.fiberwiseMultiplication (μ := unitCycleMeasure) (p := 2) (shiftField d s)
      (partialFourier (lp.single 2 (a,b) c))
  have he : (lp.single 2 (a,b) c : ProductSpace) = c • (lp.single 2 (a,b) 1 : ProductSpace) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [productShift_single]
  apply Lp.ext
  filter_upwards [partialFourier_single_ae (a-d) (b-s),
    partialFourier_single_ae a b,
    Klausen.fiberwiseMultiplication_apply_ae (p := 2) (shiftField d s)
      (partialFourier (lp.single 2 (a,b) 1))] with q hl hr hm
  rw [hl, hm, hr]
  change fourier (a-d) q • lp.single 2 (b-s) (1 : ℂ) =
    (fourier (-d) q • relativeShift s) (fourier a q • lp.single 2 b (1 : ℂ))
  rw [smul_apply, map_smul, relativeShift_single, smul_smul,
    show a-d = -d+a by omega, fourier_add]


end KlausenLattice
