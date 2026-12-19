import VectorFourierBasis

open scoped ENNReal

namespace KlausenLattice

/-- Square-summable vectors can be pulled back along any coordinate bijection. -/
noncomputable def lpPullback {α β : Type*} (e : α ≃ β) :
    (lp (fun _ : β => ℂ) 2) ≃ₗᵢ[ℂ] lp (fun _ : α => ℂ) 2 := by
  let h : 0 < (2 : ENNReal).toReal := by norm_num
  let pull (f : lp (fun _ : β => ℂ) 2) : lp (fun _ : α => ℂ) 2 :=
    ⟨fun i => f (e i), memℓp_gen (e.summable_iff.mpr ((lp.memℓp f).summable h))⟩
  let push (f : lp (fun _ : α => ℂ) 2) : lp (fun _ : β => ℂ) 2 :=
    ⟨fun i => f (e.symm i), memℓp_gen (e.symm.summable_iff.mpr ((lp.memℓp f).summable h))⟩
  refine
    { toFun := pull
      invFun := push
      left_inv := ?_
      right_inv := ?_
      map_add' := fun x y => lp.ext rfl
      map_smul' := fun c x => lp.ext rfl
      norm_map' := ?_ }
  · intro f
    apply lp.ext
    funext i
    change f (e (e.symm i)) = f i
    rw [e.apply_symm_apply]
  · intro f
    apply lp.ext
    funext i
    change f (e.symm (e i)) = f i
    rw [e.symm_apply_apply]
  · intro f
    rw [lp.norm_eq_tsum_rpow h, lp.norm_eq_tsum_rpow h]
    change ((∑' a : α, ‖f (e a)‖ ^ (2 : ENNReal).toReal) ^
      (1 / (2 : ENNReal).toReal)) = _
    exact congrArg (fun z : ℝ => z ^ (1 / (2 : ENNReal).toReal))
      (e.tsum_eq (fun b : β => ‖f b‖ ^ (2 : ENNReal).toReal))

@[simp] theorem lpPullback_apply {α β : Type*} (e : α ≃ β)
    (f : lp (fun _ : β => ℂ) 2) (x : α) :
    lpPullback e f x = f (e x) := rfl

theorem lpPullback_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (y : β) (c : ℂ) :
    lpPullback e (lp.single 2 y c) = lp.single 2 (e.symm y) c := by
  apply lp.ext
  funext x
  simp only [lpPullback_apply, lp.coeFn_single, Pi.single_apply]
  exact if_congr (e.eq_symm_apply.symm) rfl rfl

private def pairByRelative : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def coordinatesOfRelative : ProductSpace ≃ₗᵢ[ℂ] ProductSpace :=
  lpPullback pairByRelative

@[simp] theorem coordinatesOfRelative_apply (f : ProductSpace) (x m : ℤ) :
    coordinatesOfRelative f (x,m) = f (x,x+m) := rfl

@[simp] theorem coordinatesOfRelative_symm_apply (f : ProductSpace) (x y : ℤ) :
    coordinatesOfRelative.symm f (x,y) = f (x,y-x) := rfl


end KlausenLattice
