import OutF3.Cube.Frames
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
Formal reduction of a labelled-permutation equation to sixteen tests on words.
The existence of an equality proof never relies on a decision outside the kernel.
-/

set_option autoImplicit false
namespace OutF3.Cube
open OutF3.Braid

namespace Test

abbrev State := Frame × Check.Letters

def meaning (t : State) : Frame × Q7 := (t.1, Check.value t.2)

def applyLabel (x : Target) (t : Frame × Q7) : Frame × Q7 :=
  (x.p t.1, x.f t.1 * t.2)

@[simp] theorem applyLabel_one (t : Frame × Q7) : applyLabel 1 t = t := by
  simp [applyLabel]

theorem applyLabel_mul (x y : Target) (t : Frame × Q7) :
    applyLabel (x * y) t = applyLabel x (applyLabel y t) := by
  simp [applyLabel, Equiv.Perm.mul_apply, mul_assoc]

def push (s : Strand) (t : State) : State :=
  let β := swap s.1 t.1
  let v := if s.2 then label s.1 t.1 else Check.inverse (label s.1 β)
  (β, v ++ t.2)

theorem push_sound (s : Strand) (t : State) :
    meaning (push s t) = applyLabel (image s) (meaning t) := by
  rcases s with ⟨i, b⟩
  cases b <;>
    simp only [push, meaning, applyLabel, image, Bool.false_eq_true, ↓reduceIte,
      Check.value_append, Check.value_inverse] <;> rfl

def track : Word → State → State
  | [], t => t
  | i :: w, t => push i (track w t)

theorem track_sound (w : Word) (t : State) :
    meaning (track w t) = applyLabel (read w) (meaning t) := by
  induction w with
  | nil => simp [track, read]
  | cons i w ih => rw [track, push_sound, ih, read, applyLabel_mul]

end Test

inductive Expr where
  | unit
  | mv (x y : Fin 3 × Bool)
  | flip
  | mul (u v : Expr)
  | inv (u : Expr)

namespace Expr
open Test

instance : One Expr := ⟨unit⟩
instance : Mul Expr := ⟨mul⟩
instance : Inv Expr := ⟨inv⟩

def denote : Expr → Target
  | .unit => 1
  | .mv x y => e x y
  | .flip => D
  | .mul u v => u.denote * v.denote
  | .inv u => u.denote⁻¹

def scan : Expr → Bool → State → State
  | .unit, _, t => t
  | .mv x y, b, t => track (if b then invert (move x y) else move x y) t
  | .flip, _, t => (reverseFrame t.1, t.2)
  | .mul u v, false, t => scan u false (scan v false t)
  | .mul u v, true, t => scan v true (scan u true t)
  | .inv u, b, t => scan u (!b) t

theorem scan_sound (u : Expr) (b : Bool) (t : State) :
    meaning (scan u b t) =
      applyLabel (if b then u.denote⁻¹ else u.denote) (meaning t) := by
  induction u generalizing b t with
  | unit => simp [scan, denote]
  | mv x y => cases b <;> simp [scan, denote, track_sound, e]
  | flip =>
    cases b <;> simp only [scan, denote, D_inv, ite_self, meaning, applyLabel]
      <;> exact Prod.ext rfl (one_mul _).symm
  | mul u v ih ik =>
    cases b <;> simp only [scan, ih, ik, denote, Bool.false_eq_true, ↓reduceIte,
      mul_inv_rev, applyLabel_mul]
  | inv u ih => cases b <;> simp [scan, ih, denote]

def okAt (u : Expr) (i : Frame) : Bool :=
  let t := scan u false (i, [])
  (t.1 == i) && Check.check t.2

theorem okAt_sound {u : Expr} {i : Frame} (h : u.okAt i = true) :
    u.denote.p i = i ∧ u.denote.f i = 1 := by
  unfold okAt at h
  obtain ⟨hp, hf⟩ := Bool.and_eq_true_iff.mp h
  have h1 := (beq_iff_eq.mp hp)
  have h2 := Check.check_sound hf
  have hs := scan_sound u false (i, [])
  simp only [meaning, applyLabel, Bool.false_eq_true, ↓reduceIte, Check.value, mul_one,
    h1, h2] at hs
  exact Prod.mk.inj hs.symm

theorem ok_sound {u : Expr} (h : ∀ i : Frame, u.okAt i = true) : u.denote = 1 := by
  apply Wreath.ext
  · exact Equiv.Perm.ext fun i => (okAt_sound (h i)).1
  · exact funext fun i => (okAt_sound (h i)).2

theorem eq_sound (u v : Expr) (h : ∀ i : Frame, (u * v⁻¹).okAt i = true) :
    u.denote = v.denote :=
  mul_inv_eq_one.mp (ok_sound h)

end Expr
end OutF3.Cube
