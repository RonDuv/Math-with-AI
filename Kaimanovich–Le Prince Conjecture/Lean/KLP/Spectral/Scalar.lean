import KLP.Spectral.Measure

/-! Finite scalar spectral measures and their transformation laws. -/
noncomputable section

open MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ENNReal NNReal

namespace KLP.Spectral.Action

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : Action V H)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem char_smul (μ : Measure V) (c : ℝ≥0) (a : V) :
    charFun (c • μ) a = c • charFun μ a := by
  rw [charFun_apply, integral_smul_nnreal_measure, charFun_apply]

omit [FiniteDimensional ℝ V] in
private theorem char_add (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a : V) :
    charFun (μ + ν) a = charFun μ a + charFun ν a := by
  simp only [charFun_eq_integral_innerProbChar]
  exact integral_add_measure (BoundedContinuousFunction.integrable μ _)
    (BoundedContinuousFunction.integrable ν _)

/-- The measure has total mass equal to the squared norm, including for the zero vector. -/
theorem exists_measure (x : H) :
    ∃ μ : Measure V, IsFiniteMeasure μ ∧ ∀ t, charFun μ t = ⟪x, U.act t x⟫ := by
  by_cases hx : x = 0
  · exact ⟨0, inferInstance, by simp [hx]⟩
  let y := (‖x‖ : ℂ)⁻¹ • x
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hyx : (‖x‖ : ℂ) • y = x := smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx) _
  obtain ⟨μ, hμ⟩ := U.exists_probability hy
  clear_value y
  refine ⟨‖x‖₊ ^ 2 • (μ : Measure V), inferInstance, fun t ↦ ?_⟩
  rw [char_smul, hμ]
  calc
    _ = ⟪(‖x‖ : ℂ) • y, U.act t ((‖x‖ : ℂ) • y)⟫ := by
      rw [map_smul, inner_smul_left, inner_smul_right]
      simp [NNReal.smul_def, Complex.real_smul, sq, mul_assoc]
    _ = _ := by rw [hyx]

/-- The joint frequency distribution in a vector, with frequencies in radians. -/
def law (x : H) : Measure V := (U.exists_measure x).choose

instance law_finite (x : H) : IsFiniteMeasure (U.law x) :=
  (U.exists_measure x).choose_spec.1

@[simp] theorem charFun_law (x : H) (t : V) :
    charFun (U.law x) t = ⟪x, U.act t x⟫ :=
  (U.exists_measure x).choose_spec.2 t

@[simp] theorem law_mass (x : H) : (U.law x).real Set.univ = ‖x‖ ^ 2 := by
  have h := U.charFun_law x 0
  apply Complex.ofReal_injective
  simpa [U.zero_act, inner_self_eq_norm_sq_to_K] using h

theorem law_unique (x : H) {μ : Measure V} [IsFiniteMeasure μ]
    (h : ∀ t, charFun μ t = ⟪x, U.act t x⟫) : U.law x = μ := by
  apply Measure.ext_of_charFun
  exact funext fun t ↦ (U.charFun_law x t).trans (h t).symm

@[simp] theorem law_zero : U.law 0 = 0 := U.law_unique _ (by simp)

@[simp] theorem law_translate (x : H) (s : V) : U.law (U.act s x) = U.law x := by
  apply U.law_unique
  intro t
  rw [charFun_law, ← U.add_act, add_comm, U.add_act, LinearIsometryEquiv.inner_map_map]

theorem law_smul (x : H) (a : ℂ) :
    U.law (a • x) = ‖a‖₊ ^ 2 • U.law x := by
  apply U.law_unique
  intro t
  rw [char_smul, charFun_law, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, RCLike.conj_mul]
  simp [NNReal.smul_def, Complex.real_smul]

theorem law_parallelogram (x y : H) :
    U.law (x + y) + U.law (x - y) = (U.law x + U.law y) + (U.law x + U.law y) := by
  apply Measure.ext_of_charFun
  ext t
  simp only [char_add, charFun_law, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  ring

end KLP.Spectral.Action
