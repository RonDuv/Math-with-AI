import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Basic

/-! Problem 29. The literal group extension formulation. -/
set_option autoImplicit false
open scoped Classical
namespace Surface29

/-- The two letters of handle i are (i, false) and (i, true). -/
def handle (g : ℕ) (i : Fin g) : FreeGroup (Fin g × Bool) :=
  let a : FreeGroup (Fin g × Bool) := FreeGroup.of (i, false)
  let b : FreeGroup (Fin g × Bool) := FreeGroup.of (i, true)
  a * b * a⁻¹ * b⁻¹

/-- Ordered product of g commutators. -/
def relator (g : ℕ) : FreeGroup (Fin g × Bool) :=
  ((List.finRange g).map (handle g)).prod

abbrev Surface (g : ℕ) := PresentedGroup ({relator g} : Set (FreeGroup (Fin g × Bool)))

variable {E : Type} [Group E]

/-- A path using letters of S and their inverses. The empty path is permitted. -/
def Within (S : Finset E) (x y : E) (n : ℕ) : Prop :=
  ∃ w : List E, w.length ≤ n ∧ (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ x * w.prod = y

/-- The iff forces finite shortest distance for every pair and hence generation. -/
def IsWordMetric (S : Finset E) (d : E → E → ℕ) : Prop :=
  ∀ (x y : E) (n : ℕ), d x y ≤ n ↔ Within S x y n

/-- The additive constant may absorb a factor of two and rounding. -/
def FourPoint (d : E → E → ℕ) (K : ℕ) : Prop :=
  ∀ w x y z : E, d w x + d y z ≤
    max (d w y + d x z) (d w z + d x y) + K

def WordHyperbolic (G : Type) [Group G] : Prop :=
  ∃ (S : Finset G) (d : G → G → ℕ) (K : ℕ), IsWordMetric S d ∧ FourPoint d K

def Extension (g h : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (ι : Surface g →* G) (π : G →* Surface h),
    Function.Injective ι ∧ Function.Surjective π ∧
      ∀ x : G, π x = 1 ↔ ∃ y : Surface g, ι y = x

/-- No assumption that the short exact sequence splits. -/
def Question : Prop :=
  ∃ (g h : ℕ) (G : Type) (inst : Group G),
    2 ≤ g ∧ 2 ≤ h ∧ @Extension g h G inst ∧ @WordHyperbolic G inst

end Surface29
