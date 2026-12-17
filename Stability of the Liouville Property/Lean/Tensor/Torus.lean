import Tensor.Uniform

/-! The nominal finite-alphabet padding estimate. Its alphabet and integer
increments are chosen before the modulus. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

abbrev TorusGroup (m : ℕ) := Fin 3 → ZMod m

def reduce (m : ℕ) (x : Fin 3 → ℤ) : TorusGroup m := fun i => x i

structure Torus (δ : ℝ) where
  A : Type
  [alphabet : Fintype A]
  [inhabitedA : Nonempty A]
  P : ℕ
  jump : A × Bool → Fin 3 → ℤ
  inverse : ∀ a d, jump (a,!d) = -jump (a,d)
  bounded : ∀ z i, |jump z i| ≤ (P : ℤ)
  estimate : ∀ (m : ℕ) [NeZero m], ∃ B : ℕ → ℝ,
    (∀ n : ℕ, (∑ k ∈ Finset.range n, B k) ≤ 4*(n:ℝ)/(m:ℝ)^3 + δ) ∧
    ∀ (k : ℕ) (t : TorusGroup m),
      ((Law.uniform (A × Bool)).iid (k+1)).E
        (fun z => flag ((∑ i, reduce m (jump (z i))) = t)) ≤ B k

attribute [instance] Torus.alphabet Torus.inhabitedA

def HasTori : Prop := ∀ δ : ℝ, 0 < δ → Nonempty (Torus δ)

end LiouvilleProblem.Tensor
