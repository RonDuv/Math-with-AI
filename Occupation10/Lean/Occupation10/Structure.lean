import Occupation10.StructInfinite
import Occupation10.StructSlow

/-! The growth dichotomy for groups virtually mapping onto the integers. -/
set_option autoImplicit false

namespace Occupation10
open Structural

/-- A finitely generated group with a finite-index subgroup mapping onto the
integers has quadratic upper volume growth or arbitrarily strong fixed-scale
quadratic expansion for all large finite symmetric generating sets. -/
theorem indicable_growth {G : Type} [Group G] {ℓ : G → ℕ}
    (hw : WordLength ℓ) (hi : Indicable G) : SmallBalls ℓ ∨ Wide G := by
  obtain ⟨H,hH,z,hz⟩ := hi
  have hg : Gen H := gen_index (word_gen hw)
  obtain ⟨t,ht⟩ := hz (Multiplicative.ofAdd 1)
  have hh : height z t = 1 := by simp [height,ht]
  by_cases hk : Gen z.ker
  · rcases axis_or_expands hk with ha|he
    · exact Or.inl (slow_small hw (slow_index (axis_slow z hh ha)))
    · exact Or.inr (wide_index (expands_wide z hh he))
  · exact Or.inr (wide_index (ungenerated_wide z hh hg hk))

end Occupation10
