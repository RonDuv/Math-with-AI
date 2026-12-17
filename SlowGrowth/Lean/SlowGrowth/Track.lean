import SlowGrowth.Traversal
import SlowGrowth.FoldingDot

/-! The full path. Its final gate reads the ninth bit, and all other
gates read a nonzero linear functional on the first eight bits. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path

structure Track where
  U : ℕ
  large : 4 ≤ U
  par : U % 2 = 0
  label : ℕ → V
  valid : ∀ j, label j ≠ 0

namespace Track
variable (P : Track)

def gate (x : ℕ) (h : H) : Bit :=
  if x + 2 = P.U then h.2 else dot (P.label x) h.1

def edge : Edges
  | none, x => x % 2 = 1
  | some h, x => x % 2 = 0 ∧ P.gate x h = 1

theorem matching : Matching P.edge := by
  intro a j e e'
  cases a <;> simp only [edge] at e e' <;> omega

abbrev I := Slot P.U

def root (a : Cmd) : Equiv.Perm P.I := perm P.matching P.U a

@[simp] theorem root_val (a : Cmd) (i : P.I) :
    (P.root a i).val = step P.edge P.U a i := rfl

@[simp] theorem root_twice (a : Cmd) (i : P.I) :
    P.root a (P.root a i) = i := perm_twice P.matching a i

end Track
end SlowGrowth.Path
