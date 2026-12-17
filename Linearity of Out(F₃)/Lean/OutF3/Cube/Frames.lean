import OutF3.Cube.Words
import OutF3.Cube.Reverse
import OutF3.Wreath.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
A frame is a marked vertex and a choice of orientation (false = standard).
Each crossing has a label in the seven-strand quotient, read relative to the
frame at its source. The second orientation uses the reflected label.
-/

set_option autoImplicit false

namespace OutF3.Cube
open OutF3.Braid

abbrev Frame := Fin 8 × Bool
abbrev Target := Wreath Frame Q7

open Check.Letter

def base : ℕ → Check.Letters
  | 0 => [neg 5, neg 4, neg 3, neg 2, neg 1, neg 0]
  | 1 => [pos 0]
  | 2 => [pos 1]
  | 3 => [pos 2]
  | 4 => [pos 3]
  | 5 => [pos 4]
  | 6 => [pos 5]
  | _ => [neg 0, neg 1, neg 2, neg 3, neg 4, neg 5]

def reflect : Check.Letter → Check.Letter
  | pos j => neg j.rev
  | neg j => pos j.rev

def distance (j : Fin 7) (i : Fin 8) : ℕ := (j.val + 8 - i.val) % 8

def label (j : Fin 7) (α : Frame) : Check.Letters :=
  let w := base (distance j α.1)
  if α.2 then w.map reflect else w

def swap (j : Fin 7) (α : Frame) : Frame :=
  (Equiv.swap j.castSucc j.succ α.1, α.2)

@[simp] theorem swap_swap (j : Fin 7) (α : Frame) : swap j (swap j α) = α := by
  simp [swap]

def cross (j : Fin 7) : Target :=
  ⟨(show Function.Involutive (swap j) from swap_swap j).toPerm,
    fun α => Check.value (label j α)⟩

def reverseFrame (α : Frame) : Frame := (α.1.rev, !α.2)

@[simp] theorem reverseFrame_reverseFrame (α : Frame) :
    reverseFrame (reverseFrame α) = α := by
  simp [reverseFrame]

def D : Target :=
  ⟨(show Function.Involutive reverseFrame from reverseFrame_reverseFrame).toPerm, fun _ => 1⟩

@[simp] theorem D_inv : D⁻¹ = D := by
  apply Wreath.ext
  · rfl
  · funext i
    exact inv_one

def image (s : Strand) : Target := if s.2 then cross s.1 else (cross s.1)⁻¹

def read : Word → Target
  | [] => 1
  | s :: w => image s * read w

@[simp] theorem read_append (u v : Word) : read (u ++ v) = read u * read v := by
  induction u with
  | nil => simp [read]
  | cons i u ih => simp [read, ih, mul_assoc]

@[simp] theorem image_flip (s : Strand) : image (flipCrossing s) = (image s)⁻¹ := by
  rcases s with ⟨j, b⟩
  cases b <;> simp [image, flipCrossing]

@[simp] theorem read_invert (w : Word) : read (invert w) = (read w)⁻¹ := by
  induction w with
  | nil => simp [invert, read]
  | cons t w ih =>
    rw [show invert (t :: w) = invert w ++ [flipCrossing t] by simp [invert],
      read_append, ih]
    simp [read]

def e (x y : Fin 3 × Bool) : Target := read (move x y)

end OutF3.Cube
