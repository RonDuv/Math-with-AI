import OutF3.Braid.Basic
import Mathlib.Tactic.Group

/-!
A proof checker for identities in B7 modulo its full twist. No completeness
theorem for reversing is needed. The proof below justifies each elementary
step, and the actual acceptance tests are kernel reductions.
-/
set_option autoImplicit false

namespace OutF3.Cube.Check
open OutF3.Braid

inductive Letter where
  | pos (i : Fin 6)
  | neg (i : Fin 6)
  deriving DecidableEq, Repr

open Letter
abbrev Letters := List Letter

def s (i : Fin 6) : Q7 := q7 (σ i)

def value : Letters → Q7
  | [] => 1
  | pos i :: w => s i * value w
  | neg i :: w => (s i)⁻¹ * value w

theorem value_append (u v : Letters) : value (u ++ v) = value u * value v := by
  induction u with
  | nil => simp [value]
  | cons i u ih => cases i <;> simp [value, ih, mul_assoc]

def back : Letter → Letter
  | pos i => neg i
  | neg i => pos i

def inverse (w : Letters) : Letters := w.reverse.map back

theorem value_inverse (w : Letters) : value (inverse w) = (value w)⁻¹ := by
  induction w with
  | nil => simp [inverse, value]
  | cons t w ih =>
    rw [show inverse (t :: w) = inverse w ++ [back t] by simp [inverse], value_append, ih]
    cases t <;> simp [value, back]

private theorem cross_far {i j : Fin 6} (h : Far i j) :
    (s i)⁻¹ * s j = s j * (s i)⁻¹ := by
  have hc : Commute (s i) (s j) := by
    change s i * s j = s j * s i
    simpa [s] using congrArg q7 (far h)
  exact hc.inv_left.eq

private theorem cross_near {i j : Fin 6} (h : Near i j) :
    (s i)⁻¹ * s j = s j * s i * (s j)⁻¹ * (s i)⁻¹ := by
  have hc : s i * s j * s i = s j * s i * s j := by
    simpa [s] using congrArg q7 (near h)
  apply mul_left_cancel (a := s i)
  rw [mul_inv_cancel_left, ← mul_assoc, ← mul_assoc, ← mul_assoc, hc]
  group

/--
A state (l, a, w) denotes value(l)⁻¹ value(a)⁻¹ value(w), where a is positive.
An initial pass moves negative letters right. A final pass checks that the
two sides so obtained coincide, by moving negative letters right again.
-/
def checkAux : ℕ → Bool → Letters → List (Fin 6) → Letters → Bool
  | 0, _, _, _, _ => false
  | n+1, first, l, a, [] =>
    if first then checkAux n false [] [] (l ++ a.map pos)
    else l.isEmpty && a.isEmpty
  | n+1, first, l, a, neg i :: w => checkAux n first l (i :: a) w
  | n+1, first, l, [], pos i :: w => checkAux n first (neg i :: l) [] w
  | n+1, first, l, i :: a, pos j :: w =>
    if i = j then checkAux n first l a w
    else if Near i j then checkAux n first l a (pos j :: pos i :: neg j :: neg i :: w)
    else checkAux n first l a (pos j :: neg i :: w)

theorem checkAux_sound (n : ℕ) (first : Bool) (l : Letters) (a : List (Fin 6)) (w : Letters)
    (h : checkAux n first l a w = true) :
    (value l)⁻¹ * (value (a.map pos))⁻¹ * value w = 1 := by
  induction n generalizing first l a w with
  | zero => simp [checkAux] at h
  | succ n ih =>
    cases w with
    | nil =>
      cases first with
      | false =>
        cases l <;> cases a <;> simp_all only [checkAux, Bool.false_eq_true, ↓reduceIte,
          List.isEmpty, Bool.and_self, Bool.and_false, Bool.false_and, List.map_nil, value,
          inv_one, one_mul]
      | true =>
        simp only [checkAux, ↓reduceIte] at h
        have e := ih _ _ _ _ h
        simp only [value, List.map_nil, inv_one, one_mul, value_append] at e
        rw [value, mul_one, ← mul_inv_rev]
        exact inv_eq_one.mpr (mul_eq_one_comm.mp e)
    | cons t w =>
      cases t with
      | neg i =>
        rw [checkAux] at h
        simpa only [List.map_cons, value, mul_inv_rev, mul_assoc] using ih _ _ _ _ h
      | pos j =>
        cases a with
        | nil =>
          rw [checkAux] at h
          simpa only [List.map_nil, value, mul_inv_rev, inv_inv, inv_one, mul_one, mul_assoc]
            using ih _ _ _ _ h
        | cons i a =>
          rw [checkAux] at h
          simp only [List.map_cons, value, mul_inv_rev]
          split at h
          · subst i
            simpa only [mul_assoc, inv_mul_cancel_left] using ih _ _ _ _ h
          next hne =>
            split at h
            next hn =>
              simp only [mul_assoc]
              rw [← mul_assoc (s i)⁻¹, cross_near hn]
              simpa only [value, mul_assoc] using ih _ _ _ _ h
            next hn =>
              have hf : Far i j := by unfold Near at hn; unfold Far; omega
              simp only [mul_assoc]
              rw [← mul_assoc (s i)⁻¹, cross_far hf]
              simpa only [value, mul_assoc] using ih _ _ _ _ h

def copies (w : Letters) : ℕ → Letters
  | 0 => []
  | n+1 => w ++ copies w n

theorem value_copies (w : Letters) (n : ℕ) :
    value (copies w n) = (value w)^n := by
  induction n with
  | zero => simp [copies, value]
  | succ n ih => rw [copies, value_append, ih, pow_succ']

def twist : Letters := copies [pos 0, pos 1, pos 2, pos 3, pos 4, pos 5] 7

theorem value_twist : value twist = 1 := by
  rw [twist, value_copies]
  simpa only [fullTwist, rotation, map_pow, map_mul, value, s, mul_one, mul_assoc] using
    q7_twist

/-- Count positive and negative letters. -/
def counts : ℕ → ℕ → Letters → ℕ × ℕ
  | p, n, [] => (p, n)
  | p, n, pos _ :: w => counts (p+1) n w
  | p, n, neg _ :: w => counts p (n+1) w

/-- Balance the exponent sum by appending full twists in the quotient. -/
def adjust (w : Letters) : Letters :=
  let c := counts 0 0 w
  if c.1 ≤ c.2 then copies twist ((c.2 - c.1) / 42)
  else copies (inverse twist) ((c.1 - c.2) / 42)

theorem value_adjust (w : Letters) : value (adjust w) = 1 := by
  unfold adjust
  dsimp only
  split <;> simp [value_copies, value_inverse, value_twist]

def check (w : Letters) : Bool := checkAux 12000 true [] [] (w ++ adjust w)

theorem check_sound {w : Letters} (h : check w = true) : value w = 1 := by
  have e := checkAux_sound 12000 true [] [] (w ++ adjust w) h
  simpa [value_append, value_adjust, value] using e

end OutF3.Cube.Check
