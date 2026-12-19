import FourierShift

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KlausenLattice

private noncomputable def restrictRelative (m : ℤ) : ProductSpace →L[ℂ] ProductSpace :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun p => if p.2 = m then f p else 0,
        (lp.memℓp f).mono' (fun p => by split <;> simp)⟩
      map_add' := fun f g => by
        apply lp.ext
        funext p
        change (if p.2 = m then f p + g p else 0) =
          (if p.2 = m then f p else 0) + (if p.2 = m then g p else 0)
        split <;> simp
      map_smul' := fun c f => by
        apply lp.ext
        funext p
        change (if p.2 = m then c * f p else 0) = c * (if p.2 = m then f p else 0)
        split <;> simp }
    1 (fun f => by
      rw [one_mul]
      exact lp.norm_mono (by norm_num) (fun p => by
        change ‖if p.2 = m then f p else 0‖ ≤ ‖f p‖
        split <;> simp))

private theorem restrictRelative_apply (m : ℤ) (f : ProductSpace) (x h : ℤ) :
    restrictRelative m f (x,h) = if h = m then f (x,h) else 0 := rfl

noncomputable def jumpUnit (d m n : ℤ) : ProductSpace →L[ℂ] ProductSpace :=
  restrictRelative m ∘L productShift d (n-m)

theorem jumpUnit_apply (d m n x h : ℤ) (f : ProductSpace) :
    jumpUnit d m n f (x,h) = if h = m then f (x+d,n) else 0 := by
  change restrictRelative m (productShift d (n-m) f) (x,h) = _
  rw [restrictRelative_apply, productShift_apply]
  by_cases hh : h = m
  · simp [hh]
  · simp [hh]

noncomputable def relativeUnit (m n : ℤ) : RelativeSpace →L[ℂ] RelativeSpace :=
  ContinuousLinearMap.toSpanSingleton ℂ (lp.single 2 m 1 : RelativeSpace) ∘L lp.evalCLM ℂ _ 2 n

theorem relativeUnit_apply (m n : ℤ) (f : RelativeSpace) :
    relativeUnit m n f = f n • lp.single 2 m 1 := rfl

noncomputable def jumpField (d m n : ℤ) : C(UnitCycle, RelativeSpace →L[ℂ] RelativeSpace) :=
  ⟨fun q => fourier (-d) q • relativeUnit m n,
    (fourier (-d)).continuous.smul continuous_const⟩

private theorem jumpUnit_single (d m n a b : ℤ) :
    jumpUnit d m n (lp.single 2 (a,b) 1) =
      if b = n then lp.single 2 (a-d,m) 1 else 0 := by
  apply lp.ext
  funext ⟨x,h⟩
  rw [jumpUnit_apply]
  simp only [lp.coeFn_single, Pi.single_apply, Prod.mk.injEq]
  have hx : x+d = a ↔ x = a-d := by omega
  by_cases hh : h = m
  · subst h
    by_cases hb : b = n
    · simp [hb, hx, Pi.single_apply]
    · simp [hb, Ne.symm hb]
  · by_cases hb : b = n
    · simp [hb, hh]
    · simp [hb, hh]

private theorem jumpField_on_basis_of_ne (d m n a b : ℤ) (hb : b ≠ n) (q : UnitCycle) :
    jumpField d m n q (fourier a q • lp.single 2 b 1) = 0 := by
  change (fourier (-d) q • relativeUnit m n) (fourier a q • lp.single 2 b 1) = 0
  simp [relativeUnit_apply, Ne.symm hb]

private theorem partialFourier_jumpUnit_single (d m n a b : ℤ) :
    partialFourier (jumpUnit d m n (lp.single 2 (a,b) 1)) =
      Klausen.fiberwiseMultiplication (μ := unitCycleMeasure) (p := 2) (jumpField d m n)
        (partialFourier (lp.single 2 (a,b) 1)) := by
  by_cases hb : b = n
  · rw [jumpUnit_single, ite_eq_left hb]
    apply Lp.ext
    filter_upwards [partialFourier_single_ae (a-d) m, partialFourier_single_ae a b,
      Klausen.fiberwiseMultiplication_apply_ae (p := 2) (jumpField d m n)
        (partialFourier (lp.single 2 (a,b) 1))] with q hl hr hm
    rw [hl, hm, hr]
    change fourier (a-d) q • lp.single 2 m (1 : ℂ) =
      (fourier (-d) q • relativeUnit m n) (fourier a q • lp.single 2 b (1 : ℂ))
    simp [smul_smul, relativeUnit_apply, hb, show a-d = -d+a by omega, mul_comm]
  · rw [jumpUnit_single, ite_eq_right hb, map_zero]
    apply Lp.ext
    filter_upwards [partialFourier_single_ae a b, Lp.coeFn_zero RelativeSpace 2 unitCycleMeasure,
      Klausen.fiberwiseMultiplication_apply_ae (p := 2) (jumpField d m n)
        (partialFourier (lp.single 2 (a,b) 1))] with q hr hl hm
    have hz : jumpField d m n q (partialFourier (lp.single 2 (a,b) 1) q) = 0 :=
      (congrArg (jumpField d m n q) hr).trans (jumpField_on_basis_of_ne d m n a b hb q)
    exact hl.trans (hm.trans hz).symm

theorem partialFourier_jumpUnit (d m n : ℤ) :
    partialFourier.toContinuousLinearEquiv.toContinuousLinearMap ∘L jumpUnit d m n =
      (Klausen.fiberwiseMultiplication (μ := unitCycleMeasure) (p := 2) (jumpField d m n))
      ∘L partialFourier.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply lp.ext_continuousLinearMap (by simp)
  rintro ⟨a,b⟩
  apply ContinuousLinearMap.ext
  intro c
  change partialFourier (jumpUnit d m n (lp.single 2 (a,b) c)) =
    Klausen.fiberwiseMultiplication (μ := unitCycleMeasure) (p := 2) (jumpField d m n)
      (partialFourier (lp.single 2 (a,b) c))
  have he : (lp.single 2 (a,b) c : ProductSpace) =
      c • (lp.single 2 (a,b) 1 : ProductSpace) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, map_smul, map_smul, partialFourier_jumpUnit_single]


end KlausenLattice
