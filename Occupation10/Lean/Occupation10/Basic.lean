import Problem
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

set_option autoImplicit false
open scoped Classical Pointwise

namespace Occupation10

def Indicable (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ z : H →* Multiplicative ℤ, Function.Surjective z

def SmallBalls {G : Type} [Group G] (ℓ : G → ℕ) : Prop :=
  ∃ C : ℕ, ∀ r : ℕ, 1 ≤ r → ∃ B : Finset G, (∀ x, ℓ x ≤ r → x ∈ B) ∧ B.card ≤ C * r^2

def Wide (G : Type) [Group G] : Prop :=
  ∀ L : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ T : Finset G, ∀ A : Finset G, 1 ∈ A →
    (∀ a ∈ A, a⁻¹ ∈ A) → T ⊆ A → L * k^2 * A.card ≤ (A^k).card

end Occupation10
