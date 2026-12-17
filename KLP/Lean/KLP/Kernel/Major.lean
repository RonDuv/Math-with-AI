import KLP.Kernel.Mask
import KLP.Shell.Bounds

/-! One integrable function on the increment group for each position and
width. Its mass is the same for all positions and positive widths. -/

open KLP.Haar KLP.Shell KLP.Exterior MeasureTheory
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

def major (R L : ℝ) (p : positive 7) : ℝ :=
  (L ^ 6)⁻¹ * compensated (envelope (center R) L) p

def damped (R L : ℝ) (p : positive 7) : ℝ :=
  major R L p * Real.exp (-defect p / 8)

variable {L R B : ℝ}

theorem major_nonneg (R L : ℝ) (p : positive 7) : 0 ≤ major R L p :=
  mul_nonneg (by positivity) ((View.test_nonneg View.input (center R) L
    (coordinates 7 (1,p))).trans_eq (View.test_input _ _ (1,p)))

theorem damped_nonneg (R L : ℝ) (p : positive 7) : 0 ≤ damped R L p :=
  mul_nonneg (major_nonneg _ _ _) (Real.exp_pos _).le

theorem damped_le (R L : ℝ) (p : positive 7) : damped R L p ≤ major R L p :=
  mul_le_of_le_one_right (major_nonneg _ _ _) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (defect_nonneg _)) (by norm_num)))

theorem continuous_major (R L : ℝ) : Continuous (major R L) := by
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · exact (((continuous_delta 7).comp (continuous_weight 7)).neg.rexp)
  exact ((continuous_scale _ _).comp (continuous_weight 7)).mul
    ((KLP.Rows.continuous_rowDensity 7 _).comp (continuous_nAfter 7))

theorem continuous_damped (R L : ℝ) : Continuous (damped R L) :=
  (continuous_major R L).mul (continuous_defect.neg.div_const _).rexp

theorem integrable_major (R : ℝ) (hL : 0 < L) : Integrable (major R L) (rightP 7) :=
  (compensated_integrable (envelope_integrable (center R) hL)).const_mul _

theorem integral_major (R : ℝ) (hL : 0 < L) :
    (∫ p, major R L p ∂rightP 7) = mass := by
  unfold major
  rw [integral_const_mul, compensated_integral, envelope_integral _ hL,
    inv_mul_cancel_left₀ (pow_ne_zero 6 hL.ne')]

theorem integrable_damped (R : ℝ) (hL : 0 < L) : Integrable (damped R L) (rightP 7) := by
  refine (integrable_major R hL).mono' (continuous_damped _ _).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (damped_nonneg _ _ _)]
  exact damped_le _ _ _

theorem integral_damped (R : ℝ) (hL : 0 < L) :
    (∫ p, damped R L p ∂rightP 7) ≤ mass :=
  (integral_mono (integrable_damped R hL) (integrable_major R hL)
    (damped_le R L)).trans_eq (integral_major R hL)

theorem damped_tail (R L : ℝ) {p : positive 7} (h : B ≤ defect p) :
    damped R L p ≤ major R L p * Real.exp (-B / 8) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (major_nonneg _ _ _)

theorem weight_near {p : positive 7} (h : ‖kappa p.val - center R‖ ≤ L + B) :
    ‖weight p - center R‖ ≤ L + defect p + B := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (kappa p.val) _).trans ?_
  rw [norm_sub_rev (weight p)]
  linarith [dist_le_defect p]

theorem profile_damped (hB : 0 ≤ B) (hL : 1 ≤ L) {p : positive 7}
    (h : ‖kappa p.val - center R‖ ≤ L + B) :
    (L^6)⁻¹ * Real.exp (-delta (kappa p.val)) ≤ Real.exp ((1+B)/8) * damped R L p := by
  have hs := scale_lower hB (defect_nonneg p) hL (weight_near h)
  have hr := row_majorant (3/4) (by norm_num) p
  have he := mul_le_mul hs hr (Real.exp_pos _).le ((Real.exp_pos _).le.trans hs)
  calc
    _ = Real.exp ((1+B)/8) * ((L^6)⁻¹ * (Real.exp (-delta (weight p)) *
        (Real.exp (-(1 + defect p + B) / 8) * Real.exp (-(3/4) * defect p))) *
        Real.exp (-defect p / 8)) := by
      rw [mul_left_comm, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      unfold defect
      ring
    _ ≤ _ := by
      unfold damped major compensated envelope
      gcongr

theorem major_bin (R L W : ℝ) (n : ℕ) (p : positive 7) :
    bin W n p * damped R L p ≤ major R L p * Real.exp (-((n:ℝ)*W) / 8) := by
  by_cases h : bin W n p = 0
  · rw [h, zero_mul]
    exact mul_nonneg (major_nonneg _ _ _) (Real.exp_pos _).le
  exact (mul_le_of_le_one_left (damped_nonneg _ _ _) (bin_le_one _ _ _)).trans
    (damped_tail R L (bin_lower h))

theorem major_residual (R L W : ℝ) (n : ℕ) (p : positive 7) :
    residual W n p * damped R L p ≤ major R L p * Real.exp (-(((n:ℝ)+1)*W) / 8) := by
  by_cases h : residual W n p = 0
  · rw [h, zero_mul]
    exact mul_nonneg (major_nonneg _ _ _) (Real.exp_pos _).le
  exact (mul_le_of_le_one_left (damped_nonneg _ _ _) (residual_le_one _ _ _)).trans
    (damped_tail R L (residual_lower h).le)

end KLP.Kernel
