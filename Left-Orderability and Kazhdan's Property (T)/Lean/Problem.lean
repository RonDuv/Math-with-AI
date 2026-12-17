import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Basic

/-! Problem 34. A discrete group, a strict left-invariant total order,
and one finite Kazhdan pair for all complex unitary representations. -/
set_option autoImplicit false

namespace OrderT

def LeftOrderable (G : Type) [Group G] : Prop :=
  ∃ r : G → G → Prop,
    (∀ x : G, ¬ r x x) ∧
    (∀ x y z : G, r x y → r y z → r x z) ∧
    (∀ x y : G, x ≠ y → r x y ∨ r y x) ∧
    (∀ g x y : G, r x y → r (g * x) (g * y))

def KazhdanPair (G : Type) [Group G] (Q : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : G →* (H ≃ₗᵢ[ℂ] H)),
      (∃ v : H, ‖v‖ = 1 ∧ ∀ g ∈ Q, ‖π g v - v‖ < ε) →
        ∃ w : H, w ≠ 0 ∧ ∀ g : G, π g w = w

def PropertyT (G : Type) [Group G] : Prop :=
  ∃ (Q : Finset G) (ε : ℝ), KazhdanPair G Q ε

def Witness (G : Type) [Group G] : Prop :=
  Infinite G ∧ LeftOrderable G ∧ PropertyT G

def Question : Prop :=
  ∃ (G : Type) (grp : Group G), @Witness G grp

end OrderT
