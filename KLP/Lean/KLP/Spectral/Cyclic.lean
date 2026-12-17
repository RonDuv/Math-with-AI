import KLP.Spectral.Characters
import KLP.Spectral.Scalar

/-! The spectral model of a cyclic subspace. -/

noncomputable section
open MeasureTheory Filter FourierTransform
open scoped Topology ComplexInnerProductSpace ComplexConjugate Real ENNReal

namespace KLP.Spectral

private theorem norm_linearCombination_of_gram {ι A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] {f : ι → A} {g : ι → B}
    (h : ∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫) (l : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ f l‖ = ‖Finsupp.linearCombination ℂ g l‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, h]

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Action
variable (U : Action V H)

theorem gram (x : H) (s t : V) :
    ⟪U.act s x, U.act t x⟫ = ⟪character (U.law x) s, character (U.law x) t⟫ := by
  rw [inner_character, charFun_law]
  conv_rhs => rw [← LinearIsometryEquiv.inner_map_map (U.act s) x (U.act (t - s) x)]
  rw [← U.add_act, add_sub_cancel]

/-- The standard isometric model sending each exponential to its orbit vector. -/
def cyclic (x : H) : Lp ℂ 2 (U.law x) →ₗᵢ[ℂ] H :=
  (Finsupp.linearCombination ℂ (fun t ↦ U.act t x)).extendOfIsometry
    (dense_characters (U.law x)) (norm_linearCombination_of_gram (U.gram x))

@[simp] theorem cyclic_character (x : H) (t : V) :
    U.cyclic x (character (U.law x) t) = U.act t x := by
  let A := Finsupp.linearCombination ℂ (fun s ↦ U.act s x)
  let B := Finsupp.linearCombination ℂ (character (U.law x))
  have e : U.cyclic x (B (Finsupp.single t 1)) = A (Finsupp.single t 1) :=
    LinearMap.extendOfIsometry_eq _ _ _ _
  simpa [A, B] using e

theorem cyclic_modulation (x : H) (t : V) (f : Lp ℂ 2 (U.law x)) :
    U.cyclic x (modulation (U.law x) t f) = U.act t (U.cyclic x f) := by
  let P := fun g : Lp ℂ 2 (U.law x) ↦
    U.cyclic x (modulation (U.law x) t g) = U.act t (U.cyclic x g)
  apply (dense_characters (U.law x)).induction_on (p := P) f
  · exact isClosed_eq ((U.cyclic x).continuous.comp (modulation (U.law x) t).continuous)
      ((U.act t).continuous.comp (U.cyclic x).continuous)
  intro l
  simp only [P, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    modulation_character, cyclic_character, U.add_act]

end Action

section Indicator
variable (μ : Measure V) [IsFiniteMeasure μ] {s : Set V}

def mask (hs : MeasurableSet s) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hs (measure_ne_top μ s) 1

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem mask_ae (hs : MeasurableSet s) :
    ∀ᵐ ξ ∂μ, mask μ hs ξ = s.indicator (fun _ ↦ (1 : ℂ)) ξ :=
  indicatorConstLp_coeFn

omit [FiniteDimensional ℝ V] in
theorem mask_add_compl (hs : MeasurableSet s) :
    mask μ hs + mask μ hs.compl = character μ 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (mask μ hs) (mask μ hs.compl), mask_ae μ hs,
    mask_ae μ hs.compl, character_ae μ 0] with ξ hadd hs₁ hs₂ ht
  simp only [hadd, Pi.add_apply, hs₁, hs₂, ht]
  by_cases hξ : ξ ∈ s <;> simp [hξ]

omit [FiniteDimensional ℝ V] in
theorem inner_modulation_mask (hs : MeasurableSet s) (t : V) :
    ⟪mask μ hs, modulation μ t (mask μ hs)⟫ = charFun (μ.restrict s) t := by
  rw [L2.inner_def, charFun_apply, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [modulation_ae μ t (mask μ hs), mask_ae μ hs] with ξ h₁ h₂
  rw [h₁, h₂]
  by_cases hξ : ξ ∈ s <;> simp [hξ, RCLike.inner_apply]

end Indicator

namespace Action
variable (U : Action V H) {s : Set V}

/-- The spectral component of a vector in a Borel set of frequencies. -/
def part (hs : MeasurableSet s) (x : H) : H := U.cyclic x (mask (U.law x) hs)

theorem part_add_compl (hs : MeasurableSet s) (x : H) :
    U.part hs x + U.part hs.compl x = x := by
  rw [part, part, ← map_add, mask_add_compl, cyclic_character, U.zero_act]

theorem law_part (hs : MeasurableSet s) (x : H) :
    U.law (U.part hs x) = (U.law x).restrict s := by
  apply U.law_unique
  intro t
  rw [part, ← U.cyclic_modulation, LinearIsometry.inner_map_map, inner_modulation_mask]

theorem norm_part_sq (hs : MeasurableSet s) (x : H) :
    ‖U.part hs x‖ ^ 2 = (U.law x).real s := by
  rw [← U.law_mass, law_part, measureReal_restrict_apply_univ]

end Action
end KLP.Spectral
