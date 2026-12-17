import OutF3.Cube.Action

/-! The frame identity for single crossings, words, and reversal. -/
set_option autoImplicit false
noncomputable section
namespace OutF3.Cube
open OutF3.CubeLift

def standard (i : Fin 8) : Equiv.Perm C := rot ^ (i.val+1)

def chart (α : Frame) : Equiv.Perm C :=
  if α.2 then M * standard α.1 else standard α.1

def Fits (w : Target) (u : Equiv.Perm C) : Prop :=
  ∀ α : Frame, chart α * u = right (w.f α) * chart (w.p α)

theorem fits_one : Fits 1 1 := by
  intro α
  simp

theorem Fits.mul {x y : Target} {u v : Equiv.Perm C} (hu : Fits x u) (hv : Fits y v) :
    Fits (x * y) (v * u) := by
  intro α
  rw [← mul_assoc, hv α, mul_assoc, hu, Wreath.mul_f, right_mul, mul_assoc, Wreath.mul_p,
    Equiv.Perm.mul_apply]

theorem Fits.inv {x : Target} {u : Equiv.Perm C} (hu : Fits x u) :
    Fits x⁻¹ u⁻¹ := by
  intro α
  rw [Wreath.inv_f, right_inv, Wreath.inv_p]
  apply (eq_inv_mul_iff_mul_eq).mpr
  rw [← mul_assoc]
  apply (mul_inv_eq_iff_eq_mul).mpr
  simpa using (hu (x.p⁻¹ α)).symm

theorem standard_cross (j : Fin 7) (i : Fin 8) :
    standard i * P j = right (Check.value (base (distance j i))) *
      standard (Equiv.swap j.castSucc j.succ i) := by
  by_cases hi : i = j.castSucc
  · subst i
    rw [Equiv.swap_apply_left, show distance j j.castSucc = 0 by unfold distance; simp]
    change rot^(j.val+1) * P j = right (Check.value (base 0)) * rot^(j.val+1+1)
    rw [pow_succ' rot j.val, mul_assoc, down, ← mul_assoc, start_turn, mul_assoc,
      ← pow_add, show 2 + j.val = j.val + 1 + 1 by omega]
  by_cases hj : i = j.succ
  · subst i
    rw [Equiv.swap_apply_right, show distance j j.succ = 7 by unfold distance; simp]
    change rot^(j.val+1+1) * P j = right (Check.value (base 7)) * rot^(j.val+1)
    rw [show j.val+1+1 = 2+j.val by omega, pow_add, mul_assoc, down,
      ← mul_assoc, end_turn, mul_assoc, pow_succ']
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    have h₁ : i.val ≠ j.val := fun h => hi (Fin.ext h)
    have h₂ : i.val ≠ j.val + 1 := fun h => hj (Fin.ext h)
    have hd : 1 ≤ distance j i ∧ distance j i ≤ 6 := by unfold distance; omega
    let k : Fin 6 := ⟨distance j i - 1, by omega⟩
    have hk : distance j i = k.val + 1 := by unfold k; simp; omega
    rw [hk, single_label]
    apply shifted
    change (k.val + (i.val + 1)) % 8 = j.val
    unfold distance at hk
    omega

theorem fits_cross (j : Fin 7) : Fits (cross j) (P j) := by
  rintro ⟨i, b⟩
  change chart (i,b) * P j =
    right (Check.value (label j (i,b))) * chart (swap j (i,b))
  cases b
  · exact standard_cross j i
  · change M * standard i * P j =
      right (Check.value ((base (distance j i)).map reflect)) *
        (M * standard (Equiv.swap j.castSucc j.succ i))
    rw [right_reflect, mul_assoc, standard_cross]
    group

theorem fits_image (s : Strand) : Fits (image s) (strand s) := by
  rcases s with ⟨i, b⟩
  cases b
  · exact (fits_cross i).inv
  · exact fits_cross i

theorem fits_read (w : Word) : Fits (read w) (applyWord w) := by
  induction w with
  | nil => exact fits_one
  | cons t w ih => exact (fits_image t).mul ih

private theorem rev_rot (n : ℕ) : rev * rot^n = (rot^n)⁻¹ * rev := by
  have e : rev * rot = rot⁻¹ * rev := by
    rw [← rev_rot_rev]
    have hv : rev * rev = 1 := by rw [← pow_two, rev_sq]
    rw [mul_assoc (rev * rot), hv, mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, e, mul_assoc, ih, ← mul_assoc, ← mul_inv_rev,
      ← pow_succ, pow_succ']

private theorem chart_rev (i : Fin 8) : standard i * rev = M * standard i.rev := by
  have h : i.val + (i.rev.val + 1) = 8 := by fin_cases i <;> rfl
  have h' : (rot^(i.rev.val+1))⁻¹ = rot^i.val := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, h, rot_pow_eight]
  rw [standard, standard, M, mul_assoc, rev_rot, h', ← mul_assoc, ← pow_succ']

theorem fits_D : Fits D rev := by
  rintro ⟨i, b⟩
  change chart (i,b) * rev = right 1 * chart (reverseFrame (i,b))
  rw [right_one, one_mul]
  cases b
  · exact chart_rev i
  · change M * standard i * rev = standard i.rev
    rw [mul_assoc, chart_rev, ← mul_assoc, M_sq, one_mul]

end OutF3.Cube
