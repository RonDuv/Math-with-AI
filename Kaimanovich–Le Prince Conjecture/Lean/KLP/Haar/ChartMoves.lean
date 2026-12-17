import KLP.Haar.LinearN

/-! Left and right translations in the AN chart, including the transition from NA. -/

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

def anLeft (p : positive d) (x : Weight d × NCoords d) : Weight d × NCoords d :=
  (an d).symm (p * an d x)

def anRight (p : positive d) (x : Weight d × NCoords d) : Weight d × NCoords d :=
  (an d).symm (an d x * p)

theorem continuous_anLeft (p : positive d) : Continuous (anLeft p) :=
  (an d).symm.continuous.comp (continuous_const.mul (an d).continuous)

theorem continuous_anRight (p : positive d) : Continuous (anRight p) :=
  (an d).symm.continuous.comp ((an d).continuous.mul continuous_const)

theorem anLeft_fst (p : positive d) (t : Weight d) (v : NCoords d) :
    (anLeft p (t, v)).1 = weight p + t := by
  change weight (p * (a t * unipotent v)) = _
  simp [weight_mul]

theorem anRight_fst (p : positive d) (t : Weight d) (v : NCoords d) :
    (anRight p (t, v)).1 = t + weight p := by
  change weight (a t * unipotent v * p) = _
  simp [weight_mul]

def leftShear (p : positive d) (t : Weight d) : positive d :=
  (a (weight p + t))⁻¹ * p * a t

@[simp] theorem weight_leftShear (p : positive d) (t : Weight d) :
    weight (leftShear p t) = 0 := by
  rw [leftShear, weight_mul, weight_mul, weight_inv, weight_a, weight_a,
    add_assoc, neg_add_cancel]

theorem anLeft_snd (p : positive d) (t : Weight d) (v : NCoords d) :
    (anLeft p (t, v)).2 =
      entries (leftShear p t).val.val + preMul (leftShear p t) v := by
  change nAfter (p * (a t * unipotent v)) = _
  rw [← entries_preMul, nAfter, weight_mul, weight_mul, weight_a, weight_unipotent,
    add_zero, leftShear, mul_assoc, mul_assoc]

def rightLinear (p : positive d) : NCoords d →ₗ[ℝ] NCoords d :=
  (preMul (a (-weight p))).comp (postMul p)

def rightShift (p : positive d) : NCoords d := preMul (a (-weight p)) (entries p.val.val)

theorem det_rightLinear (p : positive d) :
    LinearMap.det (rightLinear p) = Real.exp (-delta (weight p)) := by
  rw [rightLinear, LinearMap.det_comp, det_preMul, det_postMul, weight_a, ← Real.exp_add]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, delta, two_mul, neg_add]

theorem anRight_snd (p : positive d) (t : Weight d) (v : NCoords d) :
    (anRight p (t, v)).2 = rightShift p + rightLinear p v := by
  change nAfter (a t * unipotent v * p) = _
  rw [nAfter, weight_mul, weight_mul, weight_a, weight_unipotent, add_zero, a_add,
    mul_inv_rev, mul_assoc (a t), ← mul_assoc _ (a t), inv_mul_cancel_right, ← a_neg,
    entries_preMul_a, entries_postMul, map_add]
  rfl

theorem an_na_fst (t : Weight d) (v : NCoords d) :
    ((an d).symm (na d (t, v))).1 = t := by
  change weight (unipotent v * a t) = _
  simp [weight_mul]

theorem an_na_snd (t : Weight d) (v : NCoords d) :
    ((an d).symm (na d (t, v))).2 = rightShift (a t) + rightLinear (a t) v := by
  rw [← anRight_snd (a t) 0 v]
  change nAfter (unipotent v * a t) = nAfter (a (0 : Weight d) * unipotent v * a t)
  rw [a_zero, one_mul]

end KLP.Haar
