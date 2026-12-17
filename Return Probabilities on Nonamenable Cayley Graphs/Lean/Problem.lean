import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! The return-probability question for nonamenable simple Cayley graphs. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
variable {G : Type} [Group G]

/-- A finite nonempty symmetric generating set. Its elements give distinct
neighbors. In particular an involution contributes one neighbor. -/
def Marking (S : Finset G) : Prop :=
  S.Nonempty ∧ 1 ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ x : G, ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = x

/-- Probability to be at the identity after n right steps, starting at x. -/
def toIdentity (S : Finset G) : ℕ → G → ℝ
  | 0, x => if x = 1 then 1 else 0
  | n + 1, x => (∑ s ∈ S, toIdentity S n (x * s)) / (S.card : ℝ)

def returnProb (S : Finset G) (n : ℕ) : ℝ :=
  toIdentity S n 1

/-- All nonnegative exponential majorants with prefactor one. -/
def Rates (S : Finset G) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ n : ℕ, returnProb S n ≤ r ^ n}

/-- The sharp spectral rate. Repeated returns show this is the usual
limsup of nth roots, including for periodic walks. -/
def spectralRadius (S : Finset G) : ℝ :=
  sInf (Rates S)

/-- C is the square of a permissible constant in the unsquared inequality. -/
def ReturnBound (S : Finset G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) ^ 3 * (returnProb S n) ^ 2 ≤ C * (spectralRadius S ^ n) ^ 2

/-- Kesten's spectral formulation of nonamenability for this class of walks. -/
def Question : Prop :=
  ∀ (H : Type) [Group H] (S : Finset H),
    Marking S → spectralRadius S < 1 → ReturnBound S

end Return08
end
