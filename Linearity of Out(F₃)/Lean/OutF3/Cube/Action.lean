import OutF3.Cube.Frames
import OutF3.CubeLift.Symmetry
import OutF3.CubeLift.Words

/-!
The quotient of the braid group on the seven unmarked positions acts on
tuples from the right. A change of frame conjugates this right action.
-/
set_option autoImplicit false
noncomputable section
namespace OutF3.Cube
open OutF3.Braid OutF3.CubeLift

private def letterAction (i : Fin 6) := (P i.castSucc)⁻¹

private theorem letterFar (i j : Fin 6) (h : Far i j) :
    letterAction i * letterAction j = letterAction j * letterAction i := by
  have e : Commute (P i.castSucc) (P j.castSucc) := by
    rcases h with hij | hji
    · exact P_far _ _ hij
    · exact (P_far _ _ hji).symm
  exact e.inv_left.inv_right.eq

private theorem letterNear (i j : Fin 6) (h : Near i j) :
    letterAction i * letterAction j * letterAction i =
      letterAction j * letterAction i * letterAction j := by
  have e : P i.castSucc * P j.castSucc * P i.castSucc =
      P j.castSucc * P i.castSucc * P j.castSucc := by
    rcases h with hij | hji
    · exact P_braid _ _ hij
    · exact (P_braid _ _ hji).symm
  simpa [letterAction, mul_assoc] using congrArg (·⁻¹) e

private def braidAction : B7 →* Equiv.Perm C := Braid.lift letterAction letterFar letterNear

private theorem action_twist : braidAction fullTwist = 1 := by
  have h : braidAction rotation = (P 5 * P 4 * P 3 * P 2 * P 1 * P 0)⁻¹ := by
    simp only [Braid.rotation, map_mul, braidAction, lift_σ, letterAction, mul_inv_rev, mul_assoc]
    rfl
  rw [fullTwist, map_pow, h, inv_pow, P_full, inv_one]

private def onQuotient : Q7 →* Equiv.Perm C :=
  QuotientGroup.lift _ braidAction <|
    Subgroup.normalClosure_le_normal fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact action_twist

/-- The permutation for applying a label from the right. -/
def right (g : Q7) : Equiv.Perm C := (onQuotient g)⁻¹

@[simp] theorem right_one : right 1 = 1 := by simp [right]
@[simp] theorem right_mul (g h : Q7) : right (g * h) = right h * right g := by
  simp [right]
@[simp] theorem right_inv (g : Q7) : right g⁻¹ = (right g)⁻¹ := by simp [right]
@[simp] theorem right_s (i : Fin 6) : right (Check.s i) = P i.castSucc := by
  change (braidAction (σ i))⁻¹ = _
  simp [braidAction, letterAction]

def M : Equiv.Perm C := rot * rev

theorem M_sq : M * M = 1 := by
  rw [M, mul_assoc, ← mul_assoc rev, rev_rot_rev, mul_inv_cancel]

theorem right_reflect (w : Check.Letters) :
    right (Check.value (w.map reflect)) = M * right (Check.value w) * M⁻¹ := by
  induction w with
  | nil => simp [Check.value]
  | cons t w ih =>
    have hc (i : Fin 6) : (P i.rev.castSucc)⁻¹ = M * P i.castSucc * M⁻¹ := (M_P_M i).symm
    cases t with
    | pos i =>
      simp only [List.map_cons, reflect, Check.value, right_mul, right_inv, right_s, ih, hc]
      group
    | neg i =>
      have hci : P i.rev.castSucc = M * (P i.castSucc)⁻¹ * M⁻¹ := by
        rw [← inv_inj, hc]
        group
      simp only [List.map_cons, reflect, Check.value, right_mul, right_inv, right_s, ih, hci]
      group

theorem single_label (i : Fin 6) :
    right (Check.value (base (i.val + 1))) = P i.castSucc := by
  rw [show base (i.val + 1) = [.pos i] by fin_cases i <;> rfl]
  simp [Check.value]

theorem start_label :
    right (Check.value (base 0)) = (P 5 * P 4 * P 3 * P 2 * P 1 * P 0)⁻¹ := by
  simp only [base, Check.value, right_mul, right_inv, right_one, right_s, one_mul,
    mul_inv_rev, mul_assoc]
  rfl

theorem end_label :
    right (Check.value (base 7)) = (P 0 * P 1 * P 2 * P 3 * P 4 * P 5)⁻¹ := by
  simp only [base, Check.value, right_mul, right_inv, right_one, right_s, one_mul,
    mul_inv_rev, mul_assoc]
  rfl

private theorem spin (i j : Fin 7) (h : i.val + 1 = j.val) :
    rot * P j = P i * rot :=
  mul_inv_eq_iff_eq_mul.mp (rot_P_rot_inv i j h)

theorem down (j : Fin 7) : rot ^ j.val * P j = P 0 * rot ^ j.val := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    change rot ^ i.val * P i.castSucc = P 0 * rot ^ i.val at ih
    change rot ^ (i.val + 1) * P i.succ = P 0 * rot ^ (i.val + 1)
    rw [pow_succ, mul_assoc, spin i.castSucc i.succ rfl, ← mul_assoc, ih, mul_assoc]

theorem shifted (i j : Fin 7) (n : ℕ) (h : (i.val + n) % 8 = j.val) :
    rot^n * P j = P i * rot^n := by
  have hp : rot^(i.val+n) = rot^j.val := by
    apply pow_eq_pow_of_modEq _ rot_pow_eight
    exact h.trans (Nat.mod_eq_of_lt (by omega : j.val < 8)).symm
  apply mul_left_cancel (a := rot^i.val)
  rw [← mul_assoc, ← pow_add, hp, down, ← mul_assoc (rot^i.val), down i, mul_assoc,
    ← pow_add, hp]

private theorem spin_long (i j : Fin 7) (h : i.val + 1 = j.val) (w : Equiv.Perm C) :
    rot * (P j * w) = P i * (rot * w) := by
  rw [← mul_assoc, spin i j h, mul_assoc]

theorem start_turn : rot * P 0 = right (Check.value (base 0)) * rot^2 := by
  rw [start_label]
  symm
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [pow_two]
  calc
    rot * rot = rot * (P 6 * P 5 * P 4 * P 3 * P 2 * P 1 * P 0) := by rw [P_rotate]
    _ = _ := by
      simp only [mul_assoc]
      rw [spin_long 5 6 rfl, spin_long 4 5 rfl, spin_long 3 4 rfl,
        spin_long 2 3 rfl, spin_long 1 2 rfl, spin_long 0 1 rfl]

theorem end_turn : rot^2 * P 0 = right (Check.value (base 7)) * rot := by
  rw [end_label, shifted 6 0 2 (by decide)]
  symm
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [← mul_assoc, P_rotate_reverse, pow_two, inv_mul_cancel_left]

end OutF3.Cube
