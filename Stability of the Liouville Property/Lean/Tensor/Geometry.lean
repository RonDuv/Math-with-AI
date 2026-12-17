import Ray.Basic
import Tensor.Trace
import Tensor.Renewal

/-! The sparse cycle parameters and the conclusion expected of their labels. -/
open scoped BigOperators
open LiouvilleProblem.RankTest
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {C : ℕ → Alphabet} {V : Type} [AddCommGroup V] [Module F V]

/-- For indexing cycles, the last bit is the cycle type. In an output letter of
a linear record, the last bit instead denotes orientation. -/
abbrev Cycle (C : ℕ → Alphabet) := Letter C

def extent (C : ℕ → Alphabet) (width : ℕ → ℕ) (len : Cycle C → ℕ) (i : ℕ) : ℕ :=
  width i + 1 + ∑ c ∈ Finset.range (2*i+1), ∑ a : (C c).A × Bool, len ⟨c,a⟩

structure Geometry (C : ℕ → Alphabet) where
  ε : ℝ
  γ : ℕ → ℝ
  ℓ : ℕ → ℕ
  pos : Cycle C → ℕ
  len : Cycle C → ℕ
  N : ℕ → ℕ
  width : ℕ → ℕ
  ε_pos : 0 < ε
  γ_pos : ∀ c, 0 < γ c
  γ_sum : Summable γ
  γ_tail : ∀ c, (∑' j : ℕ, if c ≤ j then γ j else 0) ≤ 2 * γ c
  μ : ∀ (c : ℕ) (a : (C c).A),
    1/(len ⟨c,a,false⟩ : ℝ) + 1/(len ⟨c,a,true⟩ : ℝ) = ε * γ c * (C c).P a / 2
  ν : ∀ (c : ℕ) (a : (C c).A),
    (1/8)/(len ⟨c,a,false⟩ : ℝ) + 8/(len ⟨c,a,true⟩ : ℝ) = ε * γ c * (C c).Q a / 2
  le_ℓ : ∀ a, pos a ≤ ℓ a.1
  pos_inj : Function.Injective pos
  pos_min : ∀ a, 10 ≤ pos a
  len_min : ∀ a, 10 ≤ len a
  pos_even : ∀ a, Even (pos a)
  len_even : ∀ a, Even (len a)
  N_min : ∀ i, i+1 ≤ N i
  N_grow : ∀ i, 2*N i < N (i+1)
  small : ∀ i, (extent C width len i)^4 ≤ N i
  inside : ∀ i a, a.1 ≤ 2*i → pos a ≤ width i
  far_pos : ∀ i a, 2*i < a.1 → width i + 10*N i ≤ pos a
  far_len : ∀ i a, 2*i < a.1 → 10*N i ≤ len a
  far_gap : ∀ i a b, 2*i < a.1 → 2*i < b.1 → pos a < pos b → pos a + 10*N i ≤ pos b

def Geometry.η (d : Geometry C) (c : ℕ) : ℝ := 4 * d.ε * d.ℓ c * d.γ c

def Geometry.ray (d : Geometry C) : Ray.Geometry (Cycle C) where
  pos := d.pos
  len := d.len
  kind := fun j => j.2.2
  pos_pos := fun j => lt_of_lt_of_le (by decide : 0 < 10) (d.pos_min j)
  inj := d.pos_inj
  len_ge := fun j => le_trans (by decide : 4 ≤ 10) (d.len_min j)
  len_even := fun j => Nat.even_iff.mp (d.len_even j)

def oriented (j : Cycle C) (b : Bool) : Letter C := ⟨j.1, j.2.1, b⟩

def smallLabels (d : Geometry C) (g : Letter C → Aut V) : Prop :=
  ∀ i, ∃ S : Finset (Aut V), S.card ≤ d.N i * (2 * (d.N i)^2 + 1)^3 ∧
    ∀ u : List (Letter C), u.length ≤ d.N i → high (2*i+1) u = [] → (u.map g).prod ∈ S

end LiouvilleProblem.Tensor
