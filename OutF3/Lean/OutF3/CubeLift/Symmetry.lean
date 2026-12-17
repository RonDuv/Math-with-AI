import OutF3.CubeLift.Braid

/-! Renumbering adjacent crossings by cyclic shift and reversal. -/

set_option autoImplicit false

namespace OutF3.CubeLift

private theorem reverse_pos (i : Fin 7) (v : Tuple) :
    flip (pos i (flip v)) = neg i.rev v := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

private theorem unshift_pos (i : Fin 6) (v : Tuple) :
    unshift (pos i.castSucc (shift v)) = pos i.succ v := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

theorem rev_P_rev (i : Fin 7) : rev * P i * rev = (P i.rev)⁻¹ := by
  apply Equiv.ext
  intro q
  induction q using inductionOn with
  | h v hv =>
    simp only [Equiv.Perm.mul_apply, rev_mk, P_mk, P_inv_mk]
    apply mk_eq.mpr
    rw [reverse_pos]

theorem rot_inv_P_rot (i j : Fin 7) (h : i.val + 1 = j.val) :
    rot⁻¹ * P i * rot = P j := by
  let m : Fin 6 := ⟨i.val, by omega⟩
  have hi : i = m.castSucc := Fin.ext rfl
  have hj : j = m.succ := Fin.ext h.symm
  rw [hi, hj]
  apply Equiv.ext
  intro q
  induction q using inductionOn with
  | h v hv =>
    simp only [Equiv.Perm.mul_apply, rot_mk, rot_inv_mk, P_mk]
    apply mk_eq.mpr
    rw [unshift_pos]

theorem rot_P_rot_inv (i j : Fin 7) (h : i.val + 1 = j.val) :
    rot * P j * rot⁻¹ = P i := by
  rw [← rot_inv_P_rot i j h]
  group


private theorem Good.ext_tail {v w : Tuple} (hv : Good v) (hw : Good w)
    (h1 : v 1 = w 1)
    (h2 : v 2 = w 2)
    (h3 : v 3 = w 3)
    (h4 : v 4 = w 4)
    (h5 : v 5 = w 5)
    (h6 : v 6 = w 6)
    (h7 : v 7 = w 7) : v = w := by
  have e := hv.first.trans hw.first.symm
  rw [h1, h2, h3, h4, h5, h6, h7] at e
  have h0 : v 0 = w 0 := mul_right_cancel (mul_right_cancel (mul_right_cancel
    (mul_right_cancel (mul_right_cancel (mul_right_cancel (mul_right_cancel e))))))
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private theorem reverse_shift (v : Tuple) (hv : Good v) :
    pos 0 (pos 1 (pos 2 (pos 3 (pos 4 (pos 5 (pos 6 v)))))) = unshift v :=
  Good.ext_tail (((((((hv.pos 6).pos 5).pos 4).pos 3).pos 2).pos 1).pos 0)
    hv.unshift rfl rfl rfl rfl rfl rfl rfl

theorem P_rotate_reverse : P 0 * P 1 * P 2 * P 3 * P 4 * P 5 * P 6 = rot⁻¹ := by
  apply Equiv.ext
  intro q
  induction q using inductionOn with
  | h v hv =>
    simp only [Equiv.Perm.mul_apply, P_mk, rot_inv_mk]
    apply mk_eq.mpr
    rw [reverse_shift v hv]

theorem M_P_M (i : Fin 6) :
    (rot * rev) * P i.castSucc * (rot * rev)⁻¹ = (P i.rev.castSucc)⁻¹ := by
  have hi : i.castSucc.rev = i.rev.succ := by fin_cases i <;> rfl
  have hj : rev⁻¹ = rev := inv_eq_of_mul_eq_one_left (by rw [← pow_two, rev_sq])
  calc
    _ = rot * (rev * P i.castSucc * rev) * rot⁻¹ := by
      rw [mul_inv_rev, hj]
      group
    _ = rot * (P i.rev.succ)⁻¹ * rot⁻¹ := by rw [rev_P_rev, hi]
    _ = (rot * P i.rev.succ * rot⁻¹)⁻¹ := by group
    _ = (P i.rev.castSucc)⁻¹ := by rw [rot_P_rot_inv i.rev.castSucc i.rev.succ rfl]

end OutF3.CubeLift
