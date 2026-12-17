import KLP.Energy.Window

/-! Positivity by convolution, and a lower bound on one-step differences. -/
open KLP.Haar KLP.Scalar MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace KLP.Energy

theorem continuous_wave (L : ℝ) (t : Weight 7) : Continuous (fun θ => wave L θ t) := by
  simp only [wave, phase_apply]
  fun_prop

theorem integrable_wave (μ : Measure (Weight 7)) [IsFiniteMeasure μ] (L : ℝ) (t : Weight 7) :
    Integrable (fun θ => wave L θ t) μ :=
  (integrable_const (1:ℝ)).mono' (continuous_wave _ _).aestronglyMeasurable
    (.of_forall (fun _ => (wave_norm _ _ _).le))

theorem wave_sub (L : ℝ) (θ s t : Weight 7) :
    wave L θ (s-t) = wave L θ s * conj (wave L θ t) := by
  rw [wave, wave, wave, ← Complex.exp_conj, ← Complex.exp_add, map_sub]
  apply congrArg Complex.exp
  simp [phase_apply, sub_eq_add_neg]

theorem wave_diff (L : ℝ) (z : Weight 7 × Weight 7) (t : Weight 7) :
    wave L (diff z) t = wave L z.1 t * conj (wave L z.2 t) := by
  rw [wave, wave, wave, ← Complex.exp_conj, ← Complex.exp_add]
  apply congrArg Complex.exp
  simp [phase_apply, diff, sub_mul, Finset.sum_sub_distrib, sub_div]
  ring

def kernel (a L : ℝ) (t : Weight 7) : ℝ :=
  ∫ θ, (wave L θ t).re ∂window a

theorem kernel_eq (a L : ℝ) (t : Weight 7) :
    kernel a L t = ‖∫ ξ, wave L ξ t ∂cube a‖ ^ 2 := by
  have he : (∫ θ, wave L θ t ∂window a) =
      (∫ ξ, wave L ξ t ∂cube a) * conj (∫ ξ, wave L ξ t ∂cube a) := by
    rw [window, integral_map continuous_diff.measurable.aemeasurable
      (continuous_wave _ _).aestronglyMeasurable]
    simp_rw [wave_diff]
    rw [integral_prod_mul (fun ξ => wave L ξ t) (fun ξ => conj (wave L ξ t)), integral_conj]
  have hr := integral_re (integrable_wave (window a) L t)
  rw [he, Complex.mul_conj'] at hr
  simpa only [kernel, RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re] using hr

theorem kernel_nonneg (a L : ℝ) (t : Weight 7) : 0 ≤ kernel a L t := by
  rw [kernel_eq]
  exact sq_nonneg _

theorem wave_re_le_one (L : ℝ) (θ t : Weight 7) : |(wave L θ t).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (wave_norm _ _ _)

theorem integrable_re (a L : ℝ) (t : Weight 7) :
    Integrable (fun θ => (wave L θ t).re) (window a) :=
  (integrable_wave _ _ _).re

theorem kernel_lower {a L : ℝ} (hL : 0 < L) {t : Weight 7}
    (ht : 24 * a * ‖t‖ ≤ L) :
    (window a).real univ / 2 ≤ kernel a L t := by
  have he : (window a).real univ / 2 = ∫ _ : Weight 7, (1:ℝ)/2 ∂window a := by
    rw [integral_const, smul_eq_mul, mul_one_div]
  rw [he, kernel]
  refine integral_mono_ae (integrable_const _) (integrable_re _ _ _) ?_
  filter_upwards [window_ae a] with θ hθ
  have hw : ‖1 - wave L θ t‖ ≤ 1/2 := by
    rw [norm_sub_rev]
    have hn := wave_lipschitz hL θ t 0
    rw [sub_zero, show wave L θ 0 = 1 by simp [wave]] at hn
    refine hn.trans ((div_le_iff₀ hL).mpr ?_)
    linarith [mul_le_mul_of_nonneg_right hθ (norm_nonneg t)]
  have hr := (Complex.re_le_norm _).trans hw
  rw [Complex.sub_re, Complex.one_re] at hr
  linarith

end KLP.Energy
