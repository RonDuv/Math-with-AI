import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-! Exact question about the upper growth exponent of a single group.
-/
set_option autoImplicit false
open scoped Classical
namespace SlowGrowth

noncomputable def letters {G : Type} [Group G] (S : Finset G) : Finset G :=
  insert (1 : G) (S ∪ S.image (fun x : G => x⁻¹))

noncomputable def ball {G : Type} [Group G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => (ball S n).biUnion (fun x => (letters S).image (fun y => x * y))

noncomputable def volume {G : Type} [Group G] (S : Finset G) (n : ℕ) : ℕ :=
  (ball S n).card

def Generates {G : Type} [Group G] (S : Finset G) : Prop :=
  ∀ g : G, ∃ n : ℕ, g ∈ ball S n

def NonPolynomial (v : ℕ → ℕ) : Prop :=
  ∀ d C : ℕ, ∃ n : ℕ, C * (n + 1) ^ d < v n

def Below (v : ℕ → ℕ) : Prop :=
  ∃ r β : ℝ, 2 < r ∧ r ^ 3 = r ^ 2 + 2 * r + 4 ∧
    0 < β ∧ β < 1 ∧ β < Real.log 2 / Real.log r ∧
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Real.log (v n : ℝ) ≤ Real.exp (β * Real.log (n : ℝ))

def Witness {G : Type} [Group G] (S : Finset G) : Prop :=
  Generates S ∧ NonPolynomial (volume S) ∧ Below (volume S)

def Question : Prop :=
  ∃ (G : Type) (grp : Group G) (S : Finset G), @Witness G grp S

end SlowGrowth
