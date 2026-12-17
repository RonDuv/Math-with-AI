import Lengths.TriangleFrames
import Lengths.CylinderPara

/-! The central side as seen in both of its parabolic end charts. -/
set_option autoImplicit false
noncomputable section
open Real
namespace Lengths.Hyp.Triangle

private theorem pt_ext_minus {p q : V} (hi : minus (pt p) = minus (pt q))
    (hj : p 1 = q 1) (hk : p 2 = q 2) : p = q := by
  apply rev.equiv.injective
  change rev.act p = rev.act q
  apply pt_ext
  · rw [rev.pt_act, rev.pt_act, rev_L, rev_L]
    simp only [plus, revMap, vec0, ← sub_eq_add_neg]
    exact hi
  · exact hj
  · exact hk

theorem C_rev_para (t x y : ℝ) :
    C.act (rev.act (para t x y)) = para (a + t) (x + exp (-t) / 2) y := by
  have hm := minus_para t x y
  apply pt_ext_minus
  · rw [Frame.pt_act, Frame.pt_act, C_L, rev_L, minus_para, neg_add, exp_add, exp_neg_a]
    simp only [minus, sideMap, revMap, vec0, vec1] at hm ⊢
    linear_combination 3 / 2 * q * hm
  · change (C.L (pt (rev.act (para t x y)))).2 1 = _
    rw [Frame.pt_act, C_L, rev_L, para_1]
    simp only [minus, sideMap, revMap, vec0, vec1, pt_snd, para_1] at hm ⊢
    linear_combination hm / 2
  · rfl

theorem rot_symm_C_para (t x y : ℝ) :
    rot.symm.act (C.act (para t x y)) = para (a + t) (-x - exp (-t) / 2) y := by
  have hm := minus_para t x y
  apply pt_ext_minus
  · rw [Frame.pt_act, Frame.pt_act, rot_symm_C_L, minus_para, neg_add, exp_add, exp_neg_a]
    simp only [minus, vec0] at hm ⊢
    linear_combination 3 / 2 * q * hm
  · change (rot.symm.L (pt (C.act (para t x y)))).2 1 = _
    rw [Frame.pt_act, rot_symm_C_L, para_1]
    simp only [minus, vec1, pt_snd, para_1] at hm ⊢
    linear_combination -hm / 2
  · change (rot.symm.L (pt (C.act (para t x y)))).2 2 = _
    rw [Frame.pt_act, rot_symm_C_L]
    rfl

theorem side_left (i : Fin 3) (s x y : ℝ) :
    (side i).act (rev.act (para (-s) x y)) =
      (E i).act (para (a - s) (x + exp s / 2) y) := by
  rw [side_act, C_rev_para, neg_neg, sub_eq_add_neg]

theorem side_right (i : Fin 3) (s x y : ℝ) :
    (side i).act (para s x y) =
      (E (i + 1)).act (para (a + s) (-x - exp (-s) / 2) y) := by
  rw [← rot_symm_C_para, E_succ, Frame.act_symm_act, side_act]

end Lengths.Hyp.Triangle
