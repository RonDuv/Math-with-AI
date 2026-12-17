import KLP.Endpoint.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Real-valued form of the second-moment estimate. -/

open MeasureTheory Filter
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace KLP.Endpoint

variable {X : Type*} [MeasurableSpace X]
variable {m : Measure X} {μ : ℕ → Measure X}

/-- A real-valued Cauchy–Schwarz bound. Square integrability is explicit to exclude the
default value of the Bochner integral on nonintegrable functions. -/
theorem setIntegral_le_sqrt {f : X → ℝ} (hf : AEStronglyMeasurable f m)
    (hi : Integrable (fun x => f x ^ 2) m) {K : ℝ} (hK : ∫ x, f x ^ 2 ∂m ≤ K)
    {A : Set X} (hA : m A ≠ ∞) :
    ∫ x in A, f x ∂m ≤ Real.sqrt K * Real.sqrt (m A).toReal := by
  have hKn : 0 ≤ K := le_trans (integral_nonneg (fun x => sq_nonneg (f x))) hK
  have hl : ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ 2 ∂m ≤ ENNReal.ofReal K := by
    have h := ENNReal.ofReal_le_ofReal hK
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg (f x))] at h
    simpa only [← ENNReal.ofReal_pow (abs_nonneg _), Real.norm_eq_abs, sq_abs] using h
  have hb := setLIntegral_le_sqrt hf.norm.aemeasurable.ennreal_ofReal hl A
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA)) hb
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hKn, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at ht
  calc
    ∫ x in A, f x ∂m ≤ ‖∫ x in A, f x ∂m‖ := le_abs_self _
    _ ≤ ∫ x in A, ‖f x‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => norm_nonneg _)
        hf.restrict.norm]
      exact ht

theorem Controls.of_integral_sq {K : ℝ} (hm : m Set.univ ≠ ∞)
    (hμ : ∀ n, μ n Set.univ ≠ ∞)
    {f : ℕ → X → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) m)
    (hi : ∀ n, Integrable (fun x => f n x ^ 2) m)
    (hd : ∀ n A, MeasurableSet A → (μ n A).toReal = ∫ x in A, f n x ∂m)
    (hsq : ∀ n, ∫ x, f n x ^ 2 ∂m ≤ K) :
    Controls m μ (fun x => ENNReal.ofReal (Real.sqrt K * Real.sqrt x.toReal)) := by
  apply Controls.of_sqrt hm hμ
  intro n A hA
  rw [hd n A hA]
  exact setIntegral_le_sqrt (hf n) (hi n) (hsq n)
    (ne_top_of_le_ne_top hm (measure_mono (Set.subset_univ A)))

end KLP.Endpoint
