import KLP.Shell.Defect

/-! Continuous scalar truncations of the displacement defect. -/

open KLP.Haar KLP.Shell
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

def mask (U t : ℝ) : ℝ := max 0 (min 1 (U + 1 - t))

def bin (W : ℝ) (n : ℕ) (p : positive 7) : ℝ :=
  mask (((n : ℝ) + 1) * W) (defect p) -
    (if n = 0 then 0 else mask ((n : ℝ) * W) (defect p))

def residual (W : ℝ) (N : ℕ) (p : positive 7) : ℝ :=
  1 - mask (((N : ℝ) + 1) * W) (defect p)

theorem mask_nonneg (U t : ℝ) : 0 ≤ mask U t := le_max_left _ _

theorem mask_le_one (U t : ℝ) : mask U t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem mask_mono {U V : ℝ} (h : U ≤ V) (t : ℝ) : mask U t ≤ mask V t :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem mask_one {U t : ℝ} (h : t ≤ U) : mask U t = 1 := by
  rw [mask, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem mask_zero {U t : ℝ} (h : U + 1 ≤ t) : mask U t = 0 := by
  rw [mask, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))]

theorem mask_diff (U s t : ℝ) : |mask U s - mask U t| ≤ |s - t| := by
  unfold mask
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  rw [show U + 1 - s - (U + 1 - t) = t - s by ring, abs_sub_comm]

theorem continuous_mask (U : ℝ) : Continuous (mask U) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))

theorem continuous_bin (W : ℝ) (n : ℕ) : Continuous (bin W n) := by
  unfold bin
  by_cases hn : n = 0
  · simp only [ite_eq_left hn, sub_zero]
    exact (continuous_mask _).comp continuous_defect
  · simp only [ite_eq_right hn]
    exact ((continuous_mask _).comp continuous_defect).sub
      ((continuous_mask _).comp continuous_defect)

theorem continuous_residual (W : ℝ) (N : ℕ) : Continuous (residual W N) :=
  continuous_const.sub ((continuous_mask _).comp continuous_defect)

@[simp] theorem bin_zero (W : ℝ) (p : positive 7) : bin W 0 p = mask W (defect p) := by
  simp [bin]

theorem bin_nonneg {W : ℝ} (hw : 0 ≤ W) (n : ℕ) (p : positive 7) : 0 ≤ bin W n p := by
  rw [bin, sub_nonneg]
  split
  · exact mask_nonneg _ _
  · exact mask_mono (by linarith) _

theorem bin_le_one (W : ℝ) (n : ℕ) (p : positive 7) : bin W n p ≤ 1 := by
  rw [bin]
  exact (sub_le_self _ (by split; exact le_rfl; exact mask_nonneg _ _)).trans (mask_le_one _ _)

theorem bin_diff (W : ℝ) (n : ℕ) (p q : positive 7) :
    |bin W n p - bin W n q| ≤ 2 * |defect p - defect q| := by
  have ha := abs_le.mp (mask_diff (((n : ℝ) + 1) * W) (defect p) (defect q))
  have hb := abs_le.mp (mask_diff ((n : ℝ) * W) (defect p) (defect q))
  rw [bin, bin, abs_le]
  split <;> constructor <;> linarith

theorem bin_lower {W : ℝ} {n : ℕ} {p : positive 7} (h : bin W n p ≠ 0) :
    (n : ℝ) * W ≤ defect p := by
  by_cases hn : n = 0
  · simpa only [hn, Nat.cast_zero, zero_mul] using defect_nonneg p
  by_contra! hl
  apply h
  have hpos := defect_nonneg p
  have hw : 0 ≤ W := by
    by_contra! hneg
    exact (hpos.trans_lt hl).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hneg.le)
  rw [bin, ite_eq_right hn, mask_one hl.le, mask_one (by linarith), sub_self]

theorem bin_upper {W : ℝ} (hw : 0 ≤ W) {n : ℕ} {p : positive 7} (h : bin W n p ≠ 0) :
    defect p < ((n : ℝ) + 1) * W + 1 := by
  by_contra! hl
  apply h
  rw [bin, mask_zero hl]
  split
  · exact sub_self _
  · rw [mask_zero (by linarith), sub_self]

theorem residual_nonneg (W : ℝ) (N : ℕ) (p : positive 7) : 0 ≤ residual W N p :=
  sub_nonneg.mpr (mask_le_one _ _)

theorem residual_le_one (W : ℝ) (N : ℕ) (p : positive 7) : residual W N p ≤ 1 :=
  sub_le_self _ (mask_nonneg _ _)

theorem residual_lower {W : ℝ} {N : ℕ} {p : positive 7} (h : residual W N p ≠ 0) :
    ((N : ℝ) + 1) * W < defect p := by
  by_contra! he
  exact h (by rw [residual, mask_one he, sub_self])

theorem sum_bin (W : ℝ) (N : ℕ) (p : positive 7) :
    ∑ n ∈ Finset.range (N + 1), bin W n p = mask (((N : ℝ) + 1) * W) (defect p) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, bin, ite_eq_right (Nat.succ_ne_zero _), Nat.cast_succ,
      add_comm, sub_add_cancel]

theorem sum_bin_residual (W : ℝ) (N : ℕ) (p : positive 7) :
    (∑ n ∈ Finset.range (N + 1), bin W n p) + residual W N p = 1 := by
  rw [sum_bin, residual, add_comm, sub_add_cancel]

end KLP.Kernel
