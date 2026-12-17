import KLP.Kernel.Major
import KLP.Haar.Amplitude

/-! Scalar windows act directly on the continuous amplitude. The sum through
any finite stage and its remainder recover the exact operator. -/

open KLP.Haar KLP.Shell MeasureTheory
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (A : Amplitude Γ) {f : positive 7 → ℝ}

def cut (hf : Continuous f) : Amplitude Γ where
  val p := (f p : ℂ) • A.val p
  continuous := (Complex.continuous_ofReal.comp hf).smul A.continuous
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact A.compact ?_
    intro p hp
    apply subset_tsupport
    intro h
    exact hp (by simp [h])

theorem cut_val (hf : Continuous f) (p : positive 7) :
    (cut A hf).val p = (f p : ℂ) • A.val p := rfl

theorem cut_atP (hf : Continuous f) (p : positive 7) (v : ZL2 Γ) :
    (cut A hf).atP p v = (f p : ℂ) • A.atP p v := by
  rw [Amplitude.atP_apply, cut_val, map_smul, smul_apply]
  rfl

def binAmp (W : ℝ) (n : ℕ) : Amplitude Γ := cut A (continuous_bin W n)

def residualAmp (W : ℝ) (N : ℕ) : Amplitude Γ := cut A (continuous_residual W N)

theorem binAmp_val (W : ℝ) (n : ℕ) (p : positive 7) :
    (binAmp A W n).val p = (bin W n p : ℂ) • A.val p := rfl

theorem residualAmp_val (W : ℝ) (N : ℕ) (p : positive 7) :
    (residualAmp A W N).val p = (residual W N p : ℂ) • A.val p := rfl

theorem sum_bin_atP (W : ℝ) (N : ℕ) (p : positive 7) (v : ZL2 Γ) :
    (∑ n ∈ Finset.range (N + 1), (binAmp A W n).atP p v) +
      (residualAmp A W N).atP p v = A.atP p v := by
  simp only [binAmp, residualAmp, cut_atP, ← Finset.sum_smul, ← add_smul,
    ← Complex.ofReal_sum, ← Complex.ofReal_add, sum_bin_residual, Complex.ofReal_one, one_smul]

theorem sum_bin_op (W : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (binAmp A W n).op) + (residualAmp A W N).op = A.op := by
  apply ContinuousLinearMap.ext
  intro v
  rw [add_apply, sum_apply]
  simp only [Amplitude.op_apply]
  have hi (n : ℕ) (_ : n ∈ Finset.range (N+1)) := (binAmp A W n).integrable_atP v
  rw [← integral_finsetSum _ hi, ← integral_add (integrable_finsetSum _ hi)
    ((residualAmp A W N).integrable_atP v)]
  exact integral_congr_ae (.of_forall fun p => sum_bin_atP A W N p v)

variable {A} {R L D W : ℝ}

theorem norm_op_of_major (hL : 0 < L)
    (h : ∀ p, ‖A.val p‖ ≤ D * major R L p) : ‖A.op‖ ≤ D * mass := by
  refine A.op_norm.trans ((integral_mono A.integrable_norm
    ((integrable_major R hL).const_mul D) h).trans_eq ?_)
  rw [integral_const_mul, integral_major R hL]

theorem norm_op_of_damped (hL : 0 < L) (hD : 0 ≤ D)
    (h : ∀ p, ‖A.val p‖ ≤ D * damped R L p) : ‖A.op‖ ≤ D * mass :=
  norm_op_of_major (R := R) hL fun p =>
    (h p).trans (mul_le_mul_of_nonneg_left (damped_le _ _ _) hD)

theorem norm_cut_of_tail (hL : 0 < L) (hD : 0 ≤ D)
    (h : ∀ p, ‖A.val p‖ ≤ D * damped R L p) (hf : Continuous f) (hf0 : ∀ p, 0 ≤ f p)
    (hf1 : ∀ p, f p ≤ 1) {B : ℝ} (hs : ∀ p, f p ≠ 0 → B ≤ defect p) :
    ‖(cut A hf).op‖ ≤ D * mass * Real.exp (-B / 8) := by
  rw [mul_right_comm]
  refine norm_op_of_major (R := R) hL ?_
  intro p
  rw [cut_val, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 p)]
  by_cases he : f p = 0
  · rw [he, zero_mul]
    exact mul_nonneg (mul_nonneg hD (Real.exp_pos _).le) (major_nonneg _ _ _)
  refine (mul_le_of_le_one_left (norm_nonneg _) (hf1 p)).trans ((h p).trans ?_)
  rw [mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (damped_tail _ _ (hs _ he)) hD

theorem norm_bin_op (hL : 0 < L) (hD : 0 ≤ D) (hw : 0 ≤ W)
    (h : ∀ p, ‖A.val p‖ ≤ D * damped R L p) (n : ℕ) :
    ‖(binAmp A W n).op‖ ≤ D * mass * Real.exp (-((n:ℝ) * W) / 8) :=
  norm_cut_of_tail hL hD h (continuous_bin W n) (bin_nonneg hw n) (bin_le_one W n)
    (fun _ => bin_lower)

theorem norm_residual_op (hL : 0 < L) (hD : 0 ≤ D)
    (h : ∀ p, ‖A.val p‖ ≤ D * damped R L p) (N : ℕ) :
    ‖(residualAmp A W N).op‖ ≤ D * mass * Real.exp (-(((N:ℝ)+1) * W) / 8) :=
  norm_cut_of_tail hL hD h (continuous_residual W N) (residual_nonneg W N)
    (residual_le_one W N) (fun _ he => (residual_lower he).le)

end KLP.Kernel
