import KLP.Spectral.Orthogonal

/-! Identifying the atom at the origin by invariance. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral.Action

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : Action V H)

theorem fixed_of_supported_zero {f : H} (hf : U.Supported {0} f) (t : V) :
    U.act t f = f := by
  have hm : ∀ᵐ ξ ∂U.law f, ξ = 0 := hf
  have he : character (U.law f) t = character (U.law f) 0 := by
    apply Lp.ext
    filter_upwards [character_ae (U.law f) t, character_ae (U.law f) 0, hm]
      with ξ hξ hξ' hzero
    rw [hξ, hξ', hzero]
    simp
  rw [← U.cyclic_character, he, U.cyclic_character, U.zero_act]

theorem fixed_proj_zero (f : H) (t : V) :
    U.act t (U.proj (measurableSet_singleton (0 : V)) f) =
      U.proj (measurableSet_singleton (0 : V)) f :=
  U.fixed_of_supported_zero (U.supported_proj _ f) t

/-- If the vector is orthogonal to all fixed vectors there is no atom at zero. -/
theorem law_zero_of_orthogonal (f : H)
    (hf : ∀ y, (∀ t, U.act t y = y) → ⟪y,f⟫ = 0) :
    U.law f {0} = 0 := by
  have h := hf _ (U.fixed_proj_zero f)
  rw [U.inner_proj_right] at h
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [← U.norm_proj_sq (measurableSet_singleton (0 : V)), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    h, map_zero]

end KLP.Spectral.Action
