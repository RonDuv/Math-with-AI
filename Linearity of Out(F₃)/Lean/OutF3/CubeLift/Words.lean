import OutF3.Cube.Words
import OutF3.CubeLift.Detect

/-! Evaluating braid words from left to right as a right action on tuples. -/

set_option autoImplicit false

namespace OutF3.CubeLift

def strand (s : Cube.Strand) : Equiv.Perm C :=
  if s.2 then P s.1 else (P s.1)⁻¹

def applyWord : Cube.Word → Equiv.Perm C
  | [] => 1
  | s :: w => applyWord w * strand s

@[simp] theorem applyWord_nil : applyWord [] = 1 := rfl

theorem applyWord_cons (s : Cube.Strand) (w : Cube.Word) :
    applyWord (s :: w) = applyWord w * strand s := rfl

theorem applyWord_append (u v : Cube.Word) :
    applyWord (u ++ v) = applyWord v * applyWord u := by
  induction u with
  | nil => simp
  | cons s u ih => rw [List.cons_append, applyWord_cons, applyWord_cons, ih, mul_assoc]

@[simp] theorem strand_flip (s : Cube.Strand) : strand (Cube.flipCrossing s) = (strand s)⁻¹ := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [strand, Cube.flipCrossing]

@[simp] theorem applyWord_invert (u : Cube.Word) :
    applyWord (Cube.invert u) = (applyWord u)⁻¹ := by
  induction u with
  | nil => simp [Cube.invert]
  | cons s u ih =>
    have e : Cube.invert (s :: u) = Cube.invert u ++ [Cube.flipCrossing s] := by
      simp [Cube.invert]
    rw [e, applyWord_append, applyWord_cons, applyWord_cons, ih, strand_flip, mul_inv_rev]
    simp

theorem act_strand (φ : MulAut F) (s : Cube.Strand) : Commute (act φ) (strand s) := by
  unfold strand
  split
  · exact act_P φ _
  · exact (act_P φ _).inv_right

theorem act_applyWord (φ : MulAut F) (w : Cube.Word) : Commute (act φ) (applyWord w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons s w ih => exact ih.mul_right (act_strand φ s)

end OutF3.CubeLift
