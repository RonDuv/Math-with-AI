import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite rank tests for the proposed counterexample. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.RankTest

abbrev F := ZMod 2

variable {A V : Type} [AddCommGroup V] [Module F V]

/-- The prefix acts on a column. Later increments multiply on the right. -/
def firstProduct {n : ℕ} (g : A → V ≃ₗ[F] V) (x : Fin n → A) (i : ℕ) : V ≃ₗ[F] V :=
  ((List.ofFn (g ∘ x)).take i).prod

def trajectory {n : ℕ} (g : A → V ≃ₗ[F] V) (v : V)
    (x : Fin n → A) (i : Fin (n+1)) : V := firstProduct g x i.val v

def columns {n : ℕ} (w : Fin (n+1) → V) : Submodule F V :=
  Submodule.span F (Set.range w)

def later {n : ℕ} (w : Fin (n+1) → V) : Submodule F V :=
  Submodule.span F (Set.range fun i : Fin n => w i.succ)

def avg [Fintype A] (ρ : A → ℝ) (n : ℕ) (f : (Fin n → A) → ℝ) : ℝ :=
  ∑ x : Fin n → A, (∏ i : Fin n, ρ (x i)) * f x

def rank [Fintype A] (ρ : A → ℝ) (g : A → V ≃ₗ[F] V) (v : V) (n : ℕ) : ℝ :=
  avg ρ n (fun x => (Module.finrank F (columns (trajectory g v x)) : ℝ))

open Classical in
def pivot [Fintype A] (ρ : A → ℝ) (g : A → V ≃ₗ[F] V) (v : V) (n : ℕ) : ℝ :=
  avg ρ n (fun x => if v ∈ later (trajectory g v x) then 0 else 1)

/-- The hypothesis for a tensor stage. The laws are symmetric because
    the construction only uses involutions and identities. -/
structure Test where
  A : Type
  [alphabet : Fintype A]
  V : Type
  [add : AddCommGroup V]
  [moduleV : Module F V]
  [finiteV : Finite V]
  g : A → V ≃ₗ[F] V
  sq : ∀ a, g a * g a = 1
  v : V
  v_ne : v ≠ 0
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
  L : ℕ
  posL : 0 < L

attribute [instance] Test.alphabet Test.add Test.moduleV Test.finiteV

def Test.r (t : Test) : ℝ := rank t.P t.g t.v t.L
def Test.p (t : Test) : ℝ := pivot t.Q t.g t.v t.L

def Separated : Prop := ∀ ε : ℝ, 0 < ε → ∃ t : Test, 0 < t.p ∧ t.r ≤ ε * t.L * t.p

end LiouvilleProblem.RankTest
