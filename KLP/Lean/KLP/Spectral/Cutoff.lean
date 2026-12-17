import KLP.Spectral.Heisenberg
import KLP.Spectral.MultiplierBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A concrete family of Schwartz convolutions exactly reproducing low frequencies. -/
noncomputable section
open MeasureTheory FourierTransform
open scoped SchwartzMap ContDiff Real

namespace KLP.Spectral

private def bump : ContDiffBump (0:ℝ) :=
  ⟨(2*π)⁻¹, 2*(2*π)⁻¹, by positivity, by
    have h : 0 < (2*π)⁻¹ := by positivity
    linarith⟩

private def smoothSymbol : 𝓢(ℝ, ℂ) :=
  (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

/-- One fixed kernel. Its integral is one and its symbol is supported in [-2,2]. -/
def kernel : 𝓢(ℝ, ℂ) := 𝓕⁻ smoothSymbol

private theorem symbol_kernel (ξ : ℝ) :
    symbol kernel ξ = ↑(bump (-(2*π)⁻¹ * ξ)) := by
  rw [symbol_fourier, ← SchwartzMap.fourier_coe, kernel, fourier_fourierInv_eq]
  rfl

theorem symbol_kernel_one {ξ : ℝ} (hξ : |ξ| ≤ 1) : symbol kernel ξ = 1 := by
  rw [symbol_kernel, bump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < (2*π)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) hξ

theorem symbol_kernel_zero {ξ : ℝ} (hξ : 2 ≤ |ξ|) : symbol kernel ξ = 0 := by
  rw [symbol_kernel, bump.zero_of_le_dist, Complex.ofReal_zero]
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < (2*π)⁻¹)]
  change 2*(2*π)⁻¹ ≤ _
  rw [mul_comm 2 ((2*π)⁻¹)]
  exact mul_le_mul_of_nonneg_left hξ (by positivity)

theorem norm_symbol_kernel_le (ξ : ℝ) : ‖symbol kernel ξ‖ ≤ 1 := by
  rw [symbol_kernel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
  exact bump.le_one

/-- The kernel at bandwidth K. -/
def cutoff (K t : ℝ) : ℂ := K * kernel (K*t)

theorem integrable_cutoff {K : ℝ} (hK : 0 < K) : Integrable (cutoff K) :=
  (kernel.integrable.comp_mul_left' hK.ne').const_mul (K:ℂ)

theorem rescale_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {K : ℝ} (hK : 0 < K) :
    (∫ t : ℝ, K • f (K*t)) = ∫ t : ℝ, f t := by
  rw [integral_smul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hK),
    smul_inv_smul₀ hK.ne']

theorem symbol_cutoff {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    symbol (cutoff K) ξ = symbol kernel (ξ/K) := by
  rw [symbol_apply, symbol_apply]
  conv_rhs => rw [← rescale_integral _ hK]
  apply integral_congr_ae
  filter_upwards with t
  simp only [cutoff, Real.inner_apply, Complex.real_smul]
  rw [show K*t*(ξ/K) = t*ξ by field_simp]
  ring

theorem symbol_cutoff_one {K ξ : ℝ} (hK : 0 < K) (hξ : |ξ| ≤ K) :
    symbol (cutoff K) ξ = 1 := by
  rw [symbol_cutoff hK]
  apply symbol_kernel_one
  rwa [abs_div, abs_of_pos hK, div_le_one hK]

theorem symbol_cutoff_zero {K ξ : ℝ} (hK : 0 < K) (hξ : 2*K ≤ |ξ|) :
    symbol (cutoff K) ξ = 0 := by
  rw [symbol_cutoff hK]
  apply symbol_kernel_zero
  rwa [abs_div, abs_of_pos hK, le_div_iff₀ hK]

theorem norm_symbol_cutoff_le {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    ‖symbol (cutoff K) ξ‖ ≤ 1 := by
  rw [symbol_cutoff hK]
  exact norm_symbol_kernel_le _

def firstMoment : ℝ := ∫ t : ℝ, |t| * ‖kernel t‖

theorem firstMoment_nonneg : 0 ≤ firstMoment :=
  integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)

theorem kernel_moment : Integrable (fun t : ℝ ↦ |t| * ‖kernel t‖) := by
  simpa only [pow_one, Real.norm_eq_abs] using kernel.integrable_pow_mul volume 1

theorem cutoff_moment_integrable {K : ℝ} (hK : 0 < K) :
    Integrable (fun t : ℝ ↦ |t| * ‖cutoff K t‖) := by
  have h := kernel_moment.comp_mul_left' hK.ne'
  simpa only [cutoff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hK,
    mul_left_comm, mul_comm, mul_assoc] using h

theorem cutoff_moment {K : ℝ} (hK : 0 < K) :
    (∫ t : ℝ, |t| * ‖cutoff K t‖) = firstMoment/K := by
  have h := Measure.integral_comp_mul_left (fun t : ℝ ↦ |t| * ‖kernel t‖) K
  simpa only [cutoff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hK,
    abs_of_pos (inv_pos.mpr hK), smul_eq_mul, firstMoment, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using h

end KLP.Spectral
