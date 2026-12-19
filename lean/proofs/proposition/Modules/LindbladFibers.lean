import FourierJumpUnit
import LaurentAndCommute
import LindbladJumpGain
import LindbladTranslation

open MeasureTheory
open scoped ENNReal BigOperators

namespace KlausenLattice

private noncomputable def partialFourierMap :
    ProductSpace →L[ℂ] PartialFourierSpace :=
  partialFourier.toContinuousLinearEquiv.toContinuousLinearMap

noncomputable def multiplyField (F : C(UnitCycle, RelativeSpace →L[ℂ] RelativeSpace)) :
    PartialFourierSpace →L[ℂ] PartialFourierSpace :=
  Klausen.fiberwiseMultiplication (μ := unitCycleMeasure) F

private noncomputable def multiplyFieldHom :
    C(UnitCycle, RelativeSpace →L[ℂ] RelativeSpace) →⋆ₐ[ℂ]
      (PartialFourierSpace →L[ℂ] PartialFourierSpace) :=
  Klausen.fiberwiseMultiplicationStarAlgHom

noncomputable def laurentLattice (S : Finset ℤ) (a : ℤ → ℂ) :
    ProductSpace →L[ℂ] ProductSpace :=
  ∑ s ∈ S, ((-Complex.I*a s) • productShift s (-s)
    + (Complex.I*star (a s)) • productShift 0 s)

noncomputable def laurentField (S : Finset ℤ) (a : ℤ → ℂ) :
    C(UnitCycle, RelativeSpace →L[ℂ] RelativeSpace) :=
  ∑ s ∈ S, ((-Complex.I*a s) • shiftField s (-s)
    + (Complex.I*star (a s)) • shiftField 0 s)

noncomputable def gainLattice (S : Finset ℤ) (b : ℤ → ℤ → ℤ → ℂ) :
    ProductSpace →L[ℂ] ProductSpace :=
  ∑ d ∈ S, ∑ m ∈ S, ∑ n ∈ S, b d m n • jumpUnit d m n

noncomputable def gainField (S : Finset ℤ) (b : ℤ → ℤ → ℤ → ℂ) :
    C(UnitCycle, RelativeSpace →L[ℂ] RelativeSpace) :=
  ∑ d ∈ S, ∑ m ∈ S, ∑ n ∈ S, b d m n • jumpField d m n

theorem laurentLattice_eval (S : Finset ℤ) (a : ℤ → ℂ) (f : ProductSpace) (x m : ℤ) :
    laurentLattice S a f (x,m) =
      -Complex.I*(∑ s ∈ S, a s * f (x+s,m-s)) +
      Complex.I*(∑ s ∈ S, f (x,m+s) * star (a s)) := by
  simp only [laurentLattice, sum_apply, lp.coeFn_sum, Finset.sum_apply,
    add_apply, lp.coeFn_add, Pi.add_apply, smul_apply,
    lp.coeFn_smul, Pi.smul_apply, productShift_apply, smul_eq_mul, sub_eq_add_neg, add_zero]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro s hs <;> ring

theorem gainLattice_eval (S : Finset ℤ) (b : ℤ → ℤ → ℤ → ℂ)
    (hb : ∀ d m n, m ∉ S → b d m n = 0) (f : ProductSpace) (x m : ℤ) :
    gainLattice S b f (x,m) = ∑ d ∈ S, ∑ n ∈ S, b d m n * f (x+d,n) := by
  simp only [gainLattice, sum_apply, lp.coeFn_sum, Finset.sum_apply, smul_apply,
    lp.coeFn_smul, Pi.smul_apply, jumpUnit_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hm : m ∈ S
  · have h (j : ℤ) :
        (∑ n ∈ S, b d j n * (if m = j then f (x+d,n) else 0)) =
          if j = m then ∑ n ∈ S, b d m n * f (x+d,n) else 0 := by
      rcases eq_or_ne j m with he | he
      · subst j
        simp
      · simp [he, Ne.symm he]
    simp_rw [h]
    simp [hm]
  · symm
    trans 0
    · simp [hb d m _ hm]
    · symm
      apply Finset.sum_eq_zero
      intro j hj
      simp [show m ≠ j from fun e => hm (e ▸ hj)]


private noncomputable def leftFourier :
    (ProductSpace →L[ℂ] ProductSpace) →L[ℂ] ProductSpace →L[ℂ] PartialFourierSpace :=
  ContinuousLinearMap.compL ℂ ProductSpace ProductSpace PartialFourierSpace partialFourierMap

private noncomputable def rightFourier :
    (PartialFourierSpace →L[ℂ] PartialFourierSpace) →L[ℂ]
      ProductSpace →L[ℂ] PartialFourierSpace :=
  (ContinuousLinearMap.compL ℂ ProductSpace PartialFourierSpace PartialFourierSpace).flip
    partialFourierMap

theorem partialFourier_laurentLattice (S : Finset ℤ) (a : ℤ → ℂ) :
    partialFourierMap ∘L laurentLattice S a = multiplyField (laurentField S a) ∘L partialFourierMap := by
  change leftFourier (laurentLattice S a) = rightFourier (multiplyFieldHom (laurentField S a))
  simp only [laurentLattice, laurentField, map_sum, map_add, map_smul]
  apply Finset.sum_congr rfl
  intro s hs
  have h₁ : leftFourier (productShift s (-s)) = rightFourier (multiplyFieldHom (shiftField s (-s))) :=
    partialFourier_productShift s (-s)
  have h₂ : leftFourier (productShift 0 s) = rightFourier (multiplyFieldHom (shiftField 0 s)) :=
    partialFourier_productShift 0 s
  rw [h₁, h₂]

theorem partialFourier_gainLattice (S : Finset ℤ) (b : ℤ → ℤ → ℤ → ℂ) :
    partialFourierMap ∘L gainLattice S b = multiplyField (gainField S b) ∘L partialFourierMap := by
  change leftFourier (gainLattice S b) = rightFourier (multiplyFieldHom (gainField S b))
  simp only [gainLattice, gainField, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have h : leftFourier (jumpUnit d m n) =
      rightFourier (multiplyFieldHom (jumpField d m n)) := partialFourier_jumpUnit d m n
  rw [h]



noncomputable def fullFourier : ProductSpace ≃ₗᵢ[ℂ] PartialFourierSpace :=
  coordinatesOfRelative.trans partialFourier

private theorem centeredInterval_eq_laurentOffsets (r : ℕ) :
    centeredInterval (2 * (r : ℤ)) = laurentOffsets (2*r) := by
  simp [centeredInterval, laurentOffsets]

private theorem gainCoefficient_outside (r : ℕ) (g : ℝ) (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hℓBand : ∀ k x y, (r : ℤ) < max |x-k| |y-k| → ℓ k x y = 0) :
    ∀ d m n, m ∉ laurentOffsets (2*r) → jumpGainCoefficient r g ℓ d m n = 0 := by
  intro d m n hm
  have he : (2*(r : ℤ)) < |m| := by
    by_contra! hM
    have he := abs_le.mp hM
    apply hm
    simpa [laurentOffsets, Finset.mem_Icc] using he
  exact jumpGainCoefficient_eq_zero r g ℓ hℓBand d m n (Or.inr (Or.inl he))

noncomputable def translatedLindblad (t : ProductSpace →L[ℂ] ProductSpace) :
    ProductSpace →L[ℂ] ProductSpace :=
  coordinatesOfRelative.conjStarAlgEquiv t

private theorem translatedLindblad_eq (r : ℕ) (g : ℝ) (h : ℤ → ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hHerm : ∀ x y, h x y = star (h y x))
    (hhBand : ∀ x y, (r : ℤ) < |x-y| → h x y = 0)
    (hℓBand : ∀ k x y, (r : ℤ) < max |x-k| |y-k| → ℓ k x y = 0)
    (hhShift : ∀ x y, h (x+1) (y+1) = h x y)
    (hℓShift : ∀ k x y, ℓ (k+1) (x+1) (y+1) = ℓ k x y)
    (t : ProductSpace →L[ℂ] ProductSpace)
    (hformula : ∀ (ρ : ProductSpace) x y, t ρ (x,y) = lindbladEntry g h ℓ ρ x y) :
    translatedLindblad t =
      laurentLattice (laurentOffsets (2*r)) (laurentCoefficient g h ℓ) +
      gainLattice (laurentOffsets (2*r)) (jumpGainCoefficient r g ℓ) := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext ⟨x,m⟩
  have hentry := hformula (coordinatesOfRelative.symm f) x (x+m)
  change _ = lindbladEntry g h ℓ (fun p : ℤ × ℤ => f (p.1,p.2-p.1)) x (x+m) at hentry
  have hsplit := lindbladEntry_finite_shifts r g h ℓ hHerm hhBand hℓBand hhShift hℓShift f x m
  have hGain := jumpGain_centered r g ℓ hℓBand hℓShift
    (fun p : ℤ × ℤ => f (p.1,p.2-p.1)) x m
  rw [centeredInterval_eq_laurentOffsets] at hGain
  have hcoords (d n : ℤ) : x+d+n-(x+d) = n := by omega
  simp_rw [hcoords] at hGain
  have hF :
      lindbladEntry g h ℓ (fun p : ℤ × ℤ => f (p.1,p.2-p.1)) x (x+m) =
        -Complex.I*(∑ s ∈ laurentOffsets (2*r), laurentCoefficient g h ℓ s*f (x+s,m-s)) +
        Complex.I*(∑ s ∈ laurentOffsets (2*r), f (x,m+s)*star (laurentCoefficient g h ℓ s)) +
        jumpGain g ℓ (fun p : ℤ × ℤ => f (p.1,p.2-p.1)) x (x+m) := hsplit
  simp only [translatedLindblad, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    coordinatesOfRelative_apply, add_apply, lp.coeFn_add, Pi.add_apply,
    laurentLattice_eval, gainLattice_eval _ _ (gainCoefficient_outside r g ℓ hℓBand)]
  exact hentry.trans (hF.trans (by rw [hGain]))

/-- Exact partial Fourier decomposition of the coordinate-form generator. -/
theorem fullFourier_lindblad (r : ℕ) (g : ℝ) (h : ℤ → ℤ → ℂ)
    (ℓ : ℤ → ℤ → ℤ → ℂ)
    (hHerm : ∀ x y, h x y = star (h y x))
    (hhBand : ∀ x y, (r : ℤ) < |x-y| → h x y = 0)
    (hℓBand : ∀ k x y, (r : ℤ) < max |x-k| |y-k| → ℓ k x y = 0)
    (hhShift : ∀ x y, h (x+1) (y+1) = h x y)
    (hℓShift : ∀ k x y, ℓ (k+1) (x+1) (y+1) = ℓ k x y)
    (t : ProductSpace →L[ℂ] ProductSpace)
    (hformula : ∀ (ρ : ProductSpace) x y, t ρ (x,y) = lindbladEntry g h ℓ ρ x y) :
    fullFourier.conjStarAlgEquiv t =
      multiplyField (laurentField (laurentOffsets (2*r)) (laurentCoefficient g h ℓ) +
        gainField (laurentOffsets (2*r)) (jumpGainCoefficient r g ℓ)) := by
  have hTrans : fullFourier.conjStarAlgEquiv t =
    partialFourier.conjStarAlgEquiv (translatedLindblad t) := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  rw [hTrans, translatedLindblad_eq r g h ℓ hHerm hhBand hℓBand hhShift hℓShift t hformula]
  rw [map_add]
  have mAdd (X Y : C(UnitCycle, RelativeSpace →L[ℂ] RelativeSpace)) :
      multiplyField (X+Y) = multiplyField X + multiplyField Y :=
    map_add multiplyFieldHom X Y
  rw [mAdd]
  have hConj (A : ProductSpace →L[ℂ] ProductSpace) (B : PartialFourierSpace →L[ℂ] PartialFourierSpace)
      (he : partialFourierMap ∘L A = B ∘L partialFourierMap) :
      partialFourier.conjStarAlgEquiv A = B := by
    apply ContinuousLinearMap.ext
    intro u
    have hx := congrArg (fun K : ProductSpace →L[ℂ] PartialFourierSpace => K (partialFourier.symm u)) he
    simpa [partialFourierMap, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using hx
  rw [hConj _ _ (partialFourier_laurentLattice _ _),
    hConj _ _ (partialFourier_gainLattice _ _)]


end KlausenLattice
