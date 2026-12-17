import KLP.Spectral.Low
import KLP.Spectral.MultiplierBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Pulling a low projection through a unitary using a pointwise choice of time.
The integral is over input times. No derivative of the chosen output time is needed. -/

noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral

def box (V : ℝ) : ℝ → ℂ := (Set.Ioc 0 V).indicator (fun _ ↦ 1)

theorem integrable_box (V : ℝ) : Integrable (box V) :=
  continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc

theorem symbol_box {V : ℝ} (hV : 0 ≤ V) (ξ : ℝ) :
    symbol (box V) ξ = ∫ t in (0:ℝ)..V, Complex.exp ((ξ * Complex.I) * t) := by
  rw [symbol_apply, intervalIntegral.integral_of_le hV, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Set.Ioc 0 V
  · simp only [box, Set.indicator_of_mem ht, mul_one, Real.inner_apply, Complex.ofReal_mul]
    congr 1
    ring
  simp [box, ht]

theorem norm_symbol_box_le {V : ℝ} (hV : 0 ≤ V) (ξ : ℝ) : ‖symbol (box V) ξ‖ ≤ V := by
  apply (norm_symbol_le _ _).trans
  have he : (fun t ↦ ‖box V t‖) = (Set.Ioc 0 V).indicator (fun _ ↦ (1:ℝ)) := by
    funext t
    by_cases ht : t ∈ Set.Ioc 0 V <;> simp [box, ht]
  rw [he, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hV]
  simp

theorem norm_symbol_box_high {V A : ℝ} (hV : 0 ≤ V) (hA : 0 < A)
    {ξ : ℝ} (hξ : A < |ξ|) : ‖symbol (box V) ξ‖ ≤ 2/A := by
  have hc : (ξ:ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (abs_pos.mp (hA.trans hξ))) Complex.I_ne_zero
  rw [symbol_box hV, integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]
  apply div_le_div₀ (by norm_num) _ hA hξ.le
  apply (norm_sub_le _ _).trans
  rw [show (ξ:ℂ) * Complex.I * V = ((ξ*V:ℝ) : ℂ)*Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, norm_one]
  norm_num

namespace Action
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (X : Action ℝ H)

omit [CompleteSpace H] in
theorem average_box (V : ℝ) (f : H) :
    X.average (box V) f = ∫ t in Set.Ioc 0 V, X.act t f := by
  rw [average, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Set.Ioc 0 V <;> simp [box, ht]

theorem norm_interval_le (f : H) {V A : ℝ} (hV : 0 ≤ V) (hA : 0 < A) :
    ‖∫ t in Set.Ioc 0 V, X.act t f‖ ≤
      V * ‖X.proj (measurable_low A) f‖ + (2/A)*‖f‖ := by
  rw [← X.average_box]
  exact X.norm_average_le_of_split (measurable_low A) (integrable_box V) f hV
    (by positivity) (fun ξ _ ↦ norm_symbol_box_le hV ξ)
    (fun _ hξ ↦ norm_symbol_box_high hV hA (lt_of_not_ge hξ))

private theorem interval_lower (P : H ≃ₗᵢ[ℂ] H) (f : H) {V B ε : ℝ} (hV : 0 ≤ V)
    (h : ∀ v ∈ Set.Ioc 0 V, ∃ s : ℝ, |s| * B ≤ 1 ∧
      ‖X.act s (P f) - P (X.act v f)‖ ≤ ε) :
    let y := X.proj (measurable_low B) (P f)
    V * (‖y‖^2 * (1/2) - ‖y‖ * ε) ≤ ‖y‖ * ‖∫ v in Set.Ioc 0 V, X.act v f‖ := by
  intro y
  have hi : Integrable (fun v ↦ X.act v f) (volume.restrict (Set.Ioc 0 V)) :=
    (X.strong f).integrableOn_Ioc
  have hi' := hi.const_inner (𝕜 := ℂ) (P.symm y)
  calc
    _ = ∫ _v in Set.Ioc 0 V, (‖y‖^2*(1/2) - ‖y‖*ε) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hV, sub_zero, smul_eq_mul]
    _ ≤ ∫ v in Set.Ioc 0 V, RCLike.re (⟪P.symm y, X.act v f⟫ : ℂ) := by
      apply integral_mono_ae (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hi'.re
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      obtain ⟨s, hs, he⟩ := h v hv
      have hl : ‖y‖^2*(1/2) ≤ ⟪y, X.act s (P f)⟫.re := X.inner_proj_low_lower (P f) hs
      have hu := (Complex.re_le_norm (⟪y, X.act s (P f) - P (X.act v f)⟫ : ℂ)).trans
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
      rw [inner_sub_right, Complex.sub_re] at hu
      rw [← P.inner_map_map, P.apply_symm_apply]
      change _ ≤ ⟪y, P (X.act v f)⟫.re
      linarith
    _ ≤ _ := by
      rw [integral_re hi', integral_inner hi]
      apply (Complex.re_le_norm _).trans
      simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ)
        (P.symm y) (∫ v in Set.Ioc 0 V, X.act v f)

/-- Choose an output time separately for each input time. No regularity or
Jacobian bound on the choice is needed. -/
theorem norm_proj_low_of_approx (P : H ≃ₗᵢ[ℂ] H) (f : H) {V A B ε : ℝ}
    (hV : 0 < V) (hA : 0 < A) (hε : 0 ≤ ε)
    (h : ∀ v ∈ Set.Ioc 0 V, ∃ s : ℝ, |s| * B ≤ 1 ∧
      ‖X.act s (P f) - P (X.act v f)‖ ≤ ε) :
    ‖X.proj (measurable_low B) (P f)‖ ≤
      2 * (‖X.proj (measurable_low A) f‖ + 2/(A*V)*‖f‖ + ε) := by
  let y := X.proj (measurable_low B) (P f)
  have hl := (X.interval_lower P f hV.le h).trans
    (mul_le_mul_of_nonneg_left (X.norm_interval_le f hV.le hA) (norm_nonneg y))
  rcases (norm_nonneg y).eq_or_lt with hz | hy
  · change ‖y‖ ≤ _
    rw [← hz]
    positivity
  apply le_of_mul_le_mul_left _ (mul_pos hV hy)
  rw [show 2/(A*V) = (2/A)/V by ring]
  have hc : V*((2/A)/V) = 2/A := mul_div_cancel₀ _ hV.ne'
  change V * ‖y‖ * ‖y‖ ≤ _
  linarith [congrArg (fun x : ℝ ↦ x*‖f‖*‖y‖) hc]

end Action
end KLP.Spectral
