import KLP.Prefix.Chart

/-! Weighted second moments for the terminal chart. -/
open KLP.Haar KLP.Exterior MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

theorem weighted_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a f : Ω → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hi : Integrable a μ)
    (hj : Integrable (fun x => a x * f x) μ) (hk : Integrable (fun x => a x * (f x)^2) μ) :
    (∫ x, a x * f x ∂μ)^2 ≤ (∫ x, a x ∂μ) * (∫ x, a x * (f x)^2 ∂μ) := by
  have he (y : Ω) :
      (∫ x, a x * f x ∂μ) * (a y * f y) ≤
      ((∫ x, a x ∂μ) / 2) * (a y * f y^2) + ((∫ x, a x * (f x)^2 ∂μ)/2) * a y := by
    have hh := integral_mono (hj.mul_const (a y * f y))
      ((hi.mul_const (a y * f y ^ 2 / 2)).add (hk.mul_const (a y / 2))) (by
        intro x
        simp only [Pi.add_apply]
        linarith [mul_nonneg (mul_nonneg (ha x) (ha y)) (sq_nonneg (f x - f y))])
    rw [integral_add' (hi.mul_const _) (hk.mul_const _), integral_mul_const,
      integral_mul_const, integral_mul_const] at hh
    exact hh.trans_eq (by ring)
  let m := ∫ x, a x ∂μ
  let b := ∫ x, a x * f x ∂μ
  let c := ∫ x, a x * (f x)^2 ∂μ
  have h := integral_mono (hj.const_mul b) ((hk.const_mul (m/2)).add (hi.const_mul (c/2))) he
  rw [integral_add' (hk.const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  change b*b ≤ m/2*c + c/2*m at h
  change b^2 ≤ m*c
  linarith

theorem mean_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hj : Integrable f μ) (hk : Integrable (fun x => (f x)^2) μ) :
    (∫ x, f x ∂μ)^2 ≤ μ.real univ * (∫ x, (f x)^2 ∂μ) := by
  simpa only [one_mul, integral_const, smul_eq_mul, mul_one] using weighted_sq (μ := μ)
    (a := fun _ => 1) (f := f) (fun _ => zero_le_one) (integrable_const _)
    (by simpa only [one_mul]) (by simpa only [one_mul])

end KLP.Prefix
