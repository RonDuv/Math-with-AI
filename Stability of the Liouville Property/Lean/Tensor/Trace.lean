import Tensor.Stop
import RankTest.Basic

/-! Abstract assumptions on the linear records seen between successive returns.
The orientation bit is uniform and independent in each nominal letter law. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

/-- The unoriented alphabet of one category. -/
structure Alphabet where
  A : Type
  [finiteA : Fintype A]
  P : A → ℝ
  Q : A → ℝ
  posP : ∀ a, 0 < P a
  posQ : ∀ a, 0 < Q a
  normP : ∑ a, P a = 1
  normQ : ∑ a, Q a = 1
  ratP : ∀ a, ∃ r : ℚ, (r : ℝ) = P a
  ratQ : ∀ a, ∃ r : ℚ, (r : ℝ) = Q a
  leP : ∀ a, P a ≤ 4 * Q a
  leQ : ∀ a, Q a ≤ 4 * P a

attribute [instance] Alphabet.finiteA

abbrev Letter (C : ℕ → Alphabet) := Σ i, (C i).A × Bool

variable {C : ℕ → Alphabet} {X : Type}

def reverse (a : Letter C) : Letter C := ⟨a.1, a.2.1, !a.2.2⟩

@[simp] theorem reverse_reverse (a : Letter C) : reverse (reverse a) = a := by
  simp [reverse]

/-- Keep only letters of category at least c. -/
def high (c : ℕ) (u : List (Letter C)) : List (Letter C) :=
  u.filter fun a => decide (c ≤ a.1)

def highest (c : ℕ) (u : List (Letter C)) : Prop :=
  high c u ≠ [] ∧ high (c+1) u = []

def Rates.mass (r : Rates X) (p : X → Prop) : ℝ :=
  ∑' x, if p x then r.wt x else 0

/-- Linear records can include empty words and repeated letters.
There is a separate write clock of unit rate. -/
structure Trace (C : ℕ → Alphabet) (γ η : ℕ → ℝ)
    (p : ∀ i, (C i).A → ℝ) (read : X → List (Letter C)) (r : Rates X) : Prop where
  simple : ∀ (i : ℕ) (a : (C i).A) (d : Bool),
    (1 - η i) * γ i * p i a / 2 ≤
      r.mass (fun x => high i (read x) = [⟨i,a,d⟩])
  upper : ∀ i, r.mass (fun x => highest i (read x)) ≤ γ i

end LiouvilleProblem.Tensor
