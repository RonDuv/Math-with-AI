import KLP.Haar.Coordinates

/-! The exact action on rotations in positive QR coordinates and its cocycle. -/

open Set Topology
open scoped QuotientGroup

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

theorem kPart_mul_right (g : G d) (p : positive d) :
    kPart (g * p.val) = kPart g := by
  simpa only [Subgroup.coe_mul, ← mul_assoc, factor] using kPart_mul (kPart g) (pPart g * p)

theorem pPart_mul_right (g : G d) (p : positive d) :
    pPart (g * p.val) = pPart g * p := by
  simpa only [Subgroup.coe_mul, ← mul_assoc, factor] using pPart_mul (kPart g) (pPart g * p)

theorem kPart_mul_left (k : rotations d) (g : G d) :
    kPart (k.val * g) = k * kPart g := by
  simpa only [Subgroup.coe_mul, mul_assoc, factor] using kPart_mul (k * kPart g) (pPart g)

theorem pPart_mul_left (k : rotations d) (g : G d) :
    pPart (k.val * g) = pPart g := by
  simpa only [Subgroup.coe_mul, mul_assoc, factor] using pPart_mul (k * kPart g) (pPart g)

theorem kPart_comp (g h : G d) : kPart (g * h) = kPart (g * (kPart h).val) := by
  simpa only [mul_assoc, factor] using kPart_mul_right (g * (kPart h).val) (pPart h)

theorem pPart_comp (g h : G d) :
    pPart (g * h) = pPart (g * (kPart h).val) * pPart h := by
  simpa only [mul_assoc, factor] using pPart_mul_right (g * (kPart h).val) (pPart h)

/-- The rotation part of the left action. -/
def act (g : G d) (k : rotations d) : rotations d := kPart (g * k.val)

/-- The positive upper triangular part of the left action. -/
def cocycle (g : G d) (k : rotations d) : positive d := pPart (g * k.val)

theorem continuous_act (g : G d) : Continuous (act g) :=
  (continuous_kPart d).comp (continuous_const.mul continuous_subtype_val)

theorem continuous_cocycle (g : G d) : Continuous (cocycle g) :=
  (continuous_pPart d).comp (continuous_const.mul continuous_subtype_val)

theorem act_mul (g h : G d) (k : rotations d) : act (g * h) k = act g (act h k) := by
  unfold act
  rw [mul_assoc, kPart_comp g (h * k.val)]

theorem cocycle_mul (g h : G d) (k : rotations d) :
    cocycle (g * h) k = cocycle g (act h k) * cocycle h k := by
  unfold act cocycle
  rw [mul_assoc, pPart_comp g (h * k.val)]

@[simp] theorem act_one (k : rotations d) : act 1 k = k := by
  simpa [act] using kPart_mul k (1 : positive d)

@[simp] theorem cocycle_one (k : rotations d) : cocycle 1 k = 1 := by
  simpa [cocycle] using pPart_mul k (1 : positive d)

@[simp] theorem act_factor (g : G d) (k : rotations d) :
    (act g k).val * (cocycle g k).val = g * k.val := factor _

theorem cocycle_inverse (g : G d) (k : rotations d) :
    cocycle g⁻¹ (act g k) = (cocycle g k)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← cocycle_mul, inv_mul_cancel, cocycle_one]

def actHomeomorph (g : G d) : rotations d ≃ₜ rotations d where
  toFun := act g
  invFun := act g⁻¹
  left_inv k := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv k := by rw [← act_mul, mul_inv_cancel, act_one]
  continuous_toFun := continuous_act g
  continuous_invFun := continuous_act g⁻¹

theorem flagProj_act (g : G d) (k : rotations d) :
    flagProj (act g k) = g • flagProj k :=
  flagProj_kPart (g * k.val)

theorem pulled_preimage (g : G d) (A : Set (Flags d)) :
    flagProj ⁻¹' pulled g A = act g ⁻¹' (flagProj ⁻¹' A) := by
  ext k
  simp only [mem_preimage, pulled, flagProj_act]

end KLP.Haar
