import KLP.Spectral.Cutoff

/-! The second kernel moment compensates the quadratic error in the output time. -/
noncomputable section
open MeasureTheory
namespace KLP.Spectral

def secondMoment : ℝ := ∫ v : ℝ, |v|^2 * ‖kernel v‖

theorem secondMoment_nonneg : 0 ≤ secondMoment :=
  integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)

theorem kernel_moment_two : Integrable (fun v : ℝ ↦ |v|^2 * ‖kernel v‖) := by
  simpa only [Real.norm_eq_abs] using kernel.integrable_pow_mul volume 2

private theorem moment_scale {K : ℝ} (hK : 0 < K) (v : ℝ) :
    |v|^2 * ‖cutoff K v‖ = K⁻¹ * (|K*v|^2 * ‖kernel (K*v)‖) := by
  rw [cutoff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK,
    abs_mul, abs_of_pos hK]
  field_simp

theorem integrable_cutoff_moment_two {K : ℝ} (hK : 0 < K) :
    Integrable (fun v : ℝ ↦ |v|^2 * ‖cutoff K v‖) := by
  simp only [moment_scale hK]
  exact (kernel_moment_two.comp_mul_left' hK.ne').const_mul _

theorem cutoff_moment_two {K : ℝ} (hK : 0 < K) :
    (∫ v : ℝ, |v|^2 * ‖cutoff K v‖) = secondMoment / K^2 := by
  simp only [moment_scale hK]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun v : ℝ ↦ |v|^2 * ‖kernel v‖), abs_of_pos (inv_pos.mpr hK),
    smul_eq_mul, secondMoment]
  ring

theorem norm_integral_cutoff_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K A B : ℝ} (hK : 0 < K) {g : ℝ → H}
    (h : ∀ v, ‖g v‖ ≤ A*|v| + B*|v|^2) :
    ‖∫ v, cutoff K v • g v‖ ≤ A*(firstMoment/K) + B*(secondMoment/K^2) := by
  have h₁ := (cutoff_moment_integrable hK).const_mul A
  have h₂ := (integrable_cutoff_moment_two hK).const_mul B
  rw [← cutoff_moment hK, ← cutoff_moment_two hK, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h₁ h₂]
  apply norm_integral_le_of_norm_le (h₁.add h₂)
  filter_upwards with v
  rw [norm_smul, Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)).trans (le_of_eq (by ring))

end KLP.Spectral
