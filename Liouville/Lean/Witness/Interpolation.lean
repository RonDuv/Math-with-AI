import Witness.Insertion

/-! Expected write ranks at a fixed horizon remain comparable after any
    increase in the frequency of writes relative to the same motions. -/
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Frequency
open Bank Tensor RankTest

variable {A V : Type} [Fintype A] [AddCommGroup V] [Module F V]
variable (g : A → Tensor.Aut V) (v : V)
variable {P Q : Law (Option A)} {q : ℝ}

/-- Concavity of expected rank pays for the possible loss of one motion. -/
theorem lower (h : Mix P Q q) (n k : ℕ) :
    (1-q) * R g v P k + q * R g v P (k+n) ≤ H g v P Q n k := by
  have hp := h.pos.le
  have hq := sub_nonneg.mpr h.le
  induction n generalizing k with
  | zero => rw [H_left, Nat.add_zero]; exact le_of_eq (by ring)
  | succ n ih =>
    rw [H_succ _ _ _ _ h, ← Nat.add_assoc]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) hp)
      (mul_le_mul_of_nonneg_left ((ih k).trans (J_lower _ _ _ _ n k)) hq))
    rw [show k+1+n=k+n+1 by omega, R_succ g v P (k+n), R_succ g v P k]
    have hdiff := mul_le_mul_of_nonneg_left (S_anti g v P k n)
      (mul_nonneg (mul_nonneg hp hq) (P.nonneg none))
    linarith only [hdiff]

/-- The correction term for the suffix cancels the added write cost. -/
theorem upper (h : Mix P Q q) {B : ℝ} (hb : 0 ≤ B) (he : q * B * P.val none = 1-q)
    (n k : ℕ) : H g v P Q n k ≤ (1+B) * R g v P (k+n) - B * R g v P k := by
  have hp := h.pos.le
  have hq := sub_nonneg.mpr h.le
  induction n generalizing k with
  | zero => rw [H_left, Nat.add_zero]; exact le_of_eq (by ring)
  | succ n ih =>
    rw [H_succ _ _ _ _ h, ← Nat.add_assoc]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih (k+1)) hp)
      (mul_le_mul_of_nonneg_left ((J_upper _ _ _ _ n k).trans
        (add_le_add_left (ih k) (S g v P k))) hq)) ?_
    rw [show k+1+n=k+n+1 by omega, R_succ g v P k]
    have hd := mul_le_mul_of_nonneg_left (R_step g v P (k+n))
      (mul_nonneg hq (add_nonneg zero_le_one hb))
    linarith only [hd, congrArg (fun z => z * S g v P k) he]

theorem comparison (h : Mix P Q q) (hw : 0 < P.val none) (n : ℕ) :
    q * R g v P n ≤ R g v Q n ∧
    R g v Q n ≤ (1 + (1-q)/(q*P.val none)) * R g v P n := by
  have hp := h.pos
  have he : q * ((1-q)/(q*P.val none)) * P.val none = 1-q := by
    field_simp
  have ht := upper g v h (div_nonneg (sub_nonneg.mpr h.le) (mul_pos hp hw).le) he n 0
  simpa only [R_zero, H_right, Nat.zero_add, mul_zero, zero_add, sub_zero] using
    And.intro (lower g v h n 0) ht

end LiouvilleProblem.Frequency
