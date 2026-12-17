import Problem
import Mathlib.Data.ZMod.Defs

/-! The common alphabet and the definition of a finite traversal. An edge
is indexed by its left endpoint. A path of parameter U has slots 0 to U. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path

abbrev Bit := ZMod 2
abbrev V := Fin 8 → Bit
abbrev H := V × Bit
abbrev Cmd := Option H
abbrev Edges := Cmd → ℕ → Prop

def dot (a b : V) : Bit := ∑ i, a i * b i

def boxEdge (f : ℕ → V) : Edges
  | none, x => x % 2 = 0
  | some h, x => x % 2 = 1 ∧ dot (f x) h.1 = 1

def step (E : Edges) (U : ℕ) (a : Cmd) (x : ℕ) : ℕ :=
  if x < U ∧ E a x then x + 1
  else if 0 < x ∧ E a (x-1) then x-1 else x

/-- Has the right endpoint been reached before the left, including the
current instant? Only used at positions at most U on a nontrivial path. -/
def hit (E : Edges) (U : ℕ) : List Cmd → ℕ → ℕ
  | [], x => if x = U then 1 else 0
  | a :: w, x => if x = U then 1 else if x = 0 then 0
    else hit E U w (step E U a x)

/-- Count the successful left departure times. -/
def tau (E : Edges) (U : ℕ) : List Cmd → ℕ
  | [] => 0
  | a :: w => hit E U w (step E U a 0) + tau E U w

end SlowGrowth.Path
