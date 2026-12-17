import KLP.Spectral.WeakTransfer

/-! Allow a distinct output time for each integration parameter of an operator.
This is the form of the high-frequency estimate used with triangular kernels. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral.Action

variable {H F Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [MeasurableSpace Ω] {μ : Measure Ω}
  (X : Action ℝ H) (Y : Action ℝ F)

/-- A scalar comparison against a low vector. -/
theorem low_inner_error {y : F} {B : ℝ} (hB : 0 ≤ B) (hy : Y.Supported (low B) y)
    (s : ℝ) (a b : F) :
    ‖⟪y,a⟫ - ⟪y,b⟫‖ ≤ ‖y‖ * (B * |s| * ‖a‖ + ‖Y.act s a - b‖) := by
  have h₁ : ‖⟪y,a⟫ - ⟪y,Y.act s a⟫‖ ≤ B * |s| * ‖y‖ * ‖a‖ := by
    rw [← (Y.act s).inner_map_map y a, ← inner_sub_left]
    apply (norm_inner_le_norm _ _).trans
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (Y.norm_sub_act_of_low hB hy s) (norm_nonneg _)
  have h₂ : ‖⟪y,Y.act s a⟫ - ⟪y,b⟫‖ ≤ ‖y‖ * ‖Y.act s a - b‖ := by
    rw [← inner_sub_right]
    exact norm_inner_le_norm _ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪y,Y.act s a⟫ _).trans
  apply (add_le_add h₁ h₂).trans
  exact le_of_eq (by ring)

theorem low_integral_error {y : F} {B : ℝ} (hB : 0 ≤ B) (hy : Y.Supported (low B) y)
    {a b : Ω → F} {w : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hw : Integrable w μ)
    (h : ∀ᵐ p ∂μ, ∃ s : ℝ, B * |s| * ‖a p‖ + ‖Y.act s (a p) - b p‖ ≤ w p) :
    ‖⟪y,∫ p, a p ∂μ⟫ - ⟪y,∫ p, b p ∂μ⟫‖ ≤ ‖y‖ * ∫ p, w p ∂μ := by
  rw [← integral_inner (𝕜 := ℂ) ha y, ← integral_inner (𝕜 := ℂ) hb y, ← integral_sub (ha.const_inner (𝕜 := ℂ) y)
    (hb.const_inner (𝕜 := ℂ) y), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hw.const_mul ‖y‖)
  filter_upwards [h] with p hp
  obtain ⟨s, hs⟩ := hp
  exact (Y.low_inner_error hB hy s (a p) (b p)).trans (mul_le_mul_of_nonneg_left hs
    (norm_nonneg y))

/-- The representation of T f as an integral may depend on the input shift v.
Only the integral identities and a pointwise error bound are used. -/
theorem norm_proj_low_integrated (T : H →L[ℂ] F) (f : H) {A B V ε : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hV : 0 < V) (hε : 0 ≤ ε)
    (h : ∀ v ∈ Set.Ioc 0 V, ∃ (a b : Ω → F) (w : Ω → ℝ),
        Integrable a μ ∧ Integrable b μ ∧ Integrable w μ ∧
        (∫ p, a p ∂μ) = T f ∧ (∫ p, b p ∂μ) = T (X.act v f) ∧ (∫ p, w p ∂μ) ≤ ε ∧
        ∀ᵐ p ∂μ, ∃ s : ℝ, B * |s| * ‖a p‖ + ‖Y.act s (a p) - b p‖ ≤ w p) :
    ‖Y.proj (measurable_low B) (T f)‖ ≤
      ‖T‖ * (‖X.proj (measurable_low A) f‖ + 2/(A*V)*‖f‖) + ε := by
  apply X.norm_proj_low_weak Y T f hA hV hε
  intro y v hv
  obtain ⟨a,b,w,ha,hb,hw,he,he',hwε,hs⟩ := h v hv
  have hl := Y.low_integral_error hB (Y.supported_proj (measurable_low B) (T f))
    ha hb hw hs
  rw [he, he'] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left hwε (norm_nonneg y))

end KLP.Spectral.Action
