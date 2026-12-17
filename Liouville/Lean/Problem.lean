import Mathlib

open scoped BigOperators
set_option autoImplicit false

namespace LiouvilleProblem

def Admissible {G : Type} [Group G] (μ : G →₀ ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧
  (∑ s ∈ μ.support, μ s) = 1 ∧
  (∀ s, μ (s⁻¹) = μ s) ∧
  Subgroup.closure (↑μ.support : Set G) = ⊤

def Liouville {G : Type} [Group G] (μ : G →₀ ℝ) : Prop :=
  ∀ f : G → ℝ, (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    (∀ x, f x = ∑ s ∈ μ.support, μ s * f (x * s)) →
    ∀ x y, f x = f y

def Stability : Prop :=
  ∀ (G : Type) [Group G] (μ ν : G →₀ ℝ),
    Admissible μ → Admissible ν → Liouville μ → Liouville ν

end LiouvilleProblem
