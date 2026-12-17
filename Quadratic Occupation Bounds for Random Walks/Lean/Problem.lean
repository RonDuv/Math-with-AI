import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Expected occupation of word balls by transient symmetric generating walks. -/
set_option autoImplicit false
open scoped ENNReal Classical

namespace Occupation10
variable {G : Type} [Group G]

/-- One finite symmetric marking realizes all minima. The empty word is allowed. -/
def WordLength (ℓ : G → ℕ) : Prop :=
  ∃ S : Finset G, (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ x : G, (∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = x ∧ w.length = ℓ x) ∧
      ∀ v : List G, (∀ s ∈ v, s ∈ S) → v.prod = x → ℓ x ≤ v.length

/-- Symmetry turns generation as a group into generation by finite positive words. -/
def Adapted (μ : G → ℝ≥0∞) : Prop :=
  ∀ x : G, ∃ w : List G, (∀ s ∈ w, 0 < μ s) ∧ w.prod = x

/-- No bound on the step size, support cardinality or moments. -/
def Law (μ : G → ℝ≥0∞) : Prop :=
  (∑' s : G, μ s) = 1 ∧ (∀ s : G, μ s⁻¹ = μ s) ∧ Adapted μ

/-- Convolution with an independent increment on the right. -/
noncomputable def step (μ p : G → ℝ≥0∞) (x : G) : ℝ≥0∞ :=
  ∑' s : G, p (x * s⁻¹) * μ s

/-- Position probabilities, including the starting time. -/
noncomputable def mass (μ : G → ℝ≥0∞) : ℕ → G → ℝ≥0∞
  | 0 => fun x => if x = 1 then 1 else 0
  | n + 1 => step μ (mass μ n)

/-- Finiteness of the expected number of visits to the identity. -/
def Transient (μ : G → ℝ≥0∞) : Prop :=
  (∑' n : ℕ, mass μ n 1) ≠ ⊤

/-- Total occupation, with all repeated visits and the whole infinite time horizon. -/
noncomputable def occupation (ℓ : G → ℕ) (μ : G → ℝ≥0∞) (r : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑' x : G, if ℓ x ≤ r then mass μ n x else 0

/-- A single finite constant for all radii. -/
def Quadratic (ℓ : G → ℕ) (μ : G → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℕ, 1 ≤ r → occupation ℓ μ r ≤ C * (r : ℝ≥0∞) ^ 2

def Question : Prop :=
  ∀ (H : Type) [Group H] (ℓ : H → ℕ) (μ : H → ℝ≥0∞),
    WordLength ℓ → Law μ → Transient μ → Quadratic ℓ μ

end Occupation10
