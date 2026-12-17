import Occupation10.End
import Occupation10.Structure
import Occupation10.Amplify
import Occupation10.LocalGrowth

/-! Quadratic total occupation of word balls. -/
set_option autoImplicit false
open scoped Classical

namespace Occupation10
variable {G : Type} [Group G] {ℓ : G → ℕ}

private theorem finite_small [Finite G] (ℓ : G → ℕ) : SmallBalls ℓ := by
  let _ := Fintype.ofFinite G
  refine ⟨Fintype.card G, fun r hr => ⟨Finset.univ, fun _ _ => Finset.mem_univ _, ?_⟩⟩
  rw [Finset.card_univ]
  exact le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hr)

/-- The alternative needed in the finite-measure heat argument. -/
theorem geometric_alternative (hw : WordLength ℓ) :
    SmallBalls ℓ ∨ ∀ S : Finset G, Marks S → Improve S := by
  cases finite_or_infinite G with
  | inl _ => exact Or.inl (finite_small ℓ)
  | inr _ =>
    by_cases hi : Indicable G
    · rcases indicable_growth hw hi with h|h
      · exact Or.inl h
      · exact Or.inr fun _ hS => improve_of_dilation hS (wide_dilation hS h)
    · exact Or.inr fun _ hS => improve_of_dilation hS (nonindicable_dilation hS hi)

/-- The generating version of the quadratic occupation conjecture. -/
theorem solution : Question := by
  intro G inst ℓ μ hw hl ht
  exact conclude hw hl ht (geometric_alternative hw)

end Occupation10
