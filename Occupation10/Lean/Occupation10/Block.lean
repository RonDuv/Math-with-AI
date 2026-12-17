import Occupation10.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

set_option autoImplicit false
open scoped Classical

namespace Occupation10
noncomputable section

def Marks {G : Type} [Group G] (S : Finset G) : Prop :=
  S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ ∀ x : G, ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = x

def avg {G : Type} (S : Finset G) (f : G → ℝ) : ℝ :=
  (∑ s ∈ S, f s) / (S.card : ℝ)

def block {G : Type} [Group G] (S : Finset G) : ℕ → (G → ℝ) → ℝ
  | 0, f => f 1
  | m+1, f => avg S (fun s => block S m (fun x => f (s*x)))

end
end Occupation10
