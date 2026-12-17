import OutF3.CubeLift.Basic

/-! The right braid action and the finite symmetries of the tuple. -/

set_option autoImplicit false

namespace OutF3.CubeLift

private theorem pos_far (i j : Fin 7) (h : i.val + 1 < j.val) (v : Tuple) :
    pos i (pos j v) = pos j (pos i v) := by
  funext k
  have h1 : i.castSucc ≠ j.castSucc := by
    intro e
    have : i.val = j.val := congrArg (Fin.val : Fin 8 → ℕ) e
    omega
  have h2 : i.castSucc ≠ j.succ := by
    intro e
    have : i.val = j.val + 1 := congrArg (Fin.val : Fin 8 → ℕ) e
    omega
  have h3 : i.succ ≠ j.castSucc := by
    intro e
    have : i.val + 1 = j.val := congrArg (Fin.val : Fin 8 → ℕ) e
    omega
  have h4 : i.succ ≠ j.succ := by
    intro e
    have : i.val + 1 = j.val + 1 := congrArg (Fin.val : Fin 8 → ℕ) e
    omega
  simp only [pos, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h1.symm, ite_eq_right h2.symm, ite_eq_right h3.symm, ite_eq_right h4.symm]
  split_ifs <;> first | rfl | grind

private theorem pos_braid (i j : Fin 7) (h : i.val + 1 = j.val) (v : Tuple) :
    pos i (pos j (pos i v)) = pos j (pos i (pos j v)) := by
  funext k
  have h0 : i.succ = j.castSucc := Fin.ext h
  have h1 : i.castSucc ≠ j.castSucc := by
    intro e
    have : i.val = j.val := congrArg (Fin.val : Fin 8 → ℕ) e
    omega
  have h2 : i.castSucc ≠ j.succ := by
    intro e
    have : i.val = j.val + 1 := congrArg (Fin.val : Fin 8 → ℕ) e
    omega
  have h3 : j.castSucc ≠ j.succ := by
    intro e
    have : j.val = j.val + 1 := congrArg (Fin.val : Fin 8 → ℕ) e
    omega
  simp only [pos, h0, ite_true, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_right h1.symm, ite_eq_right h2.symm, ite_eq_right h3.symm]
  split_ifs <;> first | rfl | solve | group | grind

theorem P_far (i j : Fin 7) (h : i.val + 1 < j.val) :
    P i * P j = P j * P i := by
  ext q
  induction q using inductionOn with
  | h v hv =>
    simp only [Equiv.Perm.mul_apply, P_mk]
    apply mk_eq.mpr
    rw [pos_far i j h]

theorem P_braid (i j : Fin 7) (h : i.val + 1 = j.val) :
    P i * P j * P i = P j * P i * P j := by
  ext q
  induction q using inductionOn with
  | h v hv =>
    simp only [Equiv.Perm.mul_apply, P_mk]
    apply mk_eq.mpr
    rw [pos_braid i j h]

theorem P_rotate : P 6 * P 5 * P 4 * P 3 * P 2 * P 1 * P 0 = rot := by
  ext q
  induction q using inductionOn with
  | h v hv =>
    simp only [Equiv.Perm.mul_apply, P_mk, rot_mk]
    symm
    apply mk_eq.mpr
    refine ⟨v 0, v 0, .inr ?_⟩
    intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change v 0 = v 0 * (v 0)⁻¹ * v 0
      simp

/-- The first seven entries shift cyclically. The last one is forced by Good. -/
private def seven (v : Tuple) : Tuple :=
  ![v 1, v 2, v 3, v 4, v 5, v 6, v 0, v 0 * (v 7)⁻¹ * v 0]

private theorem Good.seven {v : Tuple} (hv : Good v) : Good (seven v) := by
  constructor
  · have h := congrArg (fun z => v 0 * z * (v 0)⁻¹) hv.second
    change v 1 * (v 2)⁻¹ * v 3 * (v 4)⁻¹ * v 5 * (v 6)⁻¹ * v 0 *
      (v 0 * (v 7)⁻¹ * v 0)⁻¹ = 1
    simpa [mul_assoc] using h
  · have h := congrArg (fun z => (v 0)⁻¹ * z * v 0) hv.first
    change (v 1)⁻¹ * v 2 * (v 3)⁻¹ * v 4 * (v 5)⁻¹ * v 6 * (v 0)⁻¹ *
      (v 0 * (v 7)⁻¹ * v 0) = 1
    simpa [mul_assoc] using h

private theorem P_seven (v : Tuple) (hv : Good v) :
    (P 5 * P 4 * P 3 * P 2 * P 1 * P 0) (mk v hv) = mk (seven v) hv.seven := by
  simp only [Equiv.Perm.mul_apply, P_mk]
  symm
  apply mk_eq.mpr
  refine ⟨v 0, v 0, .inr ?_⟩
  intro i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change v 0 = v 0 * (v 0)⁻¹ * v 0
    simp
  · change v 7 = v 0 * (v 0 * (v 7)⁻¹ * v 0)⁻¹ * v 0
    group

private theorem Good.ext_seven {v w : Tuple} (hv : Good v) (hw : Good w)
    (h0 : v 0 = w 0)
    (h1 : v 1 = w 1)
    (h2 : v 2 = w 2)
    (h3 : v 3 = w 3)
    (h4 : v 4 = w 4)
    (h5 : v 5 = w 5)
    (h6 : v 6 = w 6) : v = w := by
  have h7 : v 7 = w 7 := by
    rw [← mul_inv_eq_one.mp hv.first, ← mul_inv_eq_one.mp hw.first,
      h0, h1, h2, h3, h4, h5, h6]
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

private theorem seven_period (v : Tuple) (hv : Good v) :
    seven (seven (seven (seven (seven (seven (seven v)))))) = v :=
  Good.ext_seven hv.seven.seven.seven.seven.seven.seven.seven hv rfl rfl rfl rfl rfl rfl rfl

private theorem full_aux (δ : Equiv.Perm C)
    (step : ∀ v hv, δ (mk v hv) = mk (seven v) hv.seven) : δ^7 = 1 := by
  apply Equiv.ext
  intro q
  induction q using inductionOn with
  | h v hv =>
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, step]
    apply mk_eq.mpr
    rw [seven_period v hv]

theorem P_full : (P 5 * P 4 * P 3 * P 2 * P 1 * P 0)^7 = 1 :=
  full_aux _ P_seven

theorem rot_pow_eight : rot^8 = 1 := by
  ext q
  induction q using inductionOn with
  | h v hv =>
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, rot_mk]
    apply mk_eq.mpr
    have eq : shift (shift (shift (shift (shift (shift (shift (shift v))))))) = v := by
      funext i
      fin_cases i <;> rfl
    rw [eq]

theorem rev_sq : rev^2 = 1 := by
  ext q
  induction q using inductionOn with
  | h v hv =>
    simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, rev_mk]
    apply mk_eq.mpr
    rw [flip_flip]

theorem rev_rot_rev : rev * rot * rev = rot⁻¹ := by
  ext q
  induction q using inductionOn with
  | h v hv =>
    simp only [Equiv.Perm.mul_apply, rev_mk, rot_mk, rot_inv_mk]
    apply mk_eq.mpr
    have eq : flip (shift (flip v)) = unshift v := by
      funext i
      fin_cases i <;> rfl
    rw [eq]

end OutF3.CubeLift
