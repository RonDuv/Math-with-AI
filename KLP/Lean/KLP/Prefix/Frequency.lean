import KLP.Products.Size

/-! The six independent gaps identify a displacement, up to quantitative
bounds that hold on the whole Cartan space. -/
open KLP.Haar KLP.Exterior KLP.Shell
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

abbrev Dir := Fin 6
abbrev Cell := Dir → ℤ

def axisIndex (i : Dir) : Fin 7 := i.succ

theorem axis_pos (i : Dir) : 0 < axisIndex i := Fin.succ_pos i
theorem axis_ne (i : Dir) : axisIndex i ≠ 0 := (axis_pos i).ne'

def label (B : Cell) : Weight 7 := fun i => B i

def gaps (t : Weight 7) : Weight 7 := fun i => height t 0 - height t (axisIndex i)

theorem gaps_add (s t : Weight 7) : gaps (s+t) = gaps s + gaps t := by
  ext i
  simp only [gaps, Pi.add_apply, height_add]
  ring

@[simp] theorem gaps_zero : gaps 0 = 0 := by
  simpa using (add_left_cancel (a := gaps 0) (b := gaps 0) (c := 0)
    (by rw [← gaps_add, add_zero, add_zero]))

theorem gaps_sub (s t : Weight 7) : gaps (s-t) = gaps s - gaps t := by
  rw [eq_sub_iff_add_eq, ← gaps_add, sub_add_cancel]

theorem continuous_gaps : Continuous gaps :=
  continuous_pi fun _ => (continuous_height _).sub (continuous_height _)

theorem gap_diff (s t : Weight 7) : ‖gaps s - gaps t‖ ≤ 4 * ‖s-t‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, gaps, gaps, abs_sub_le_iff]
  have ha := abs_sub_le_iff.mp (height_bound s t 0)
  have hb := abs_sub_le_iff.mp (height_bound s t (axisIndex i))
  constructor <;> linarith

theorem gaps_le (t : Weight 7) : ‖gaps t‖ ≤ 4 * ‖t‖ := by
  simpa using gap_diff t 0

theorem height_zero_le (t : Weight 7) : |height t 0| ≤ ‖gaps t‖ := by
  have h (i : Fin 7) : |height t 0 - height t i| ≤ ‖gaps t‖ := by
    cases i using Fin.cases with
    | zero => simpa using (norm_nonneg (gaps t))
    | succ i => exact norm_le_pi_norm (gaps t) i
  have he := (Finset.abs_sum_le_sum_abs (fun i => height t 0 - height t i) Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => h i))
  simp only [Finset.sum_sub_distrib, sum_height, sub_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast] at he
  exact le_of_mul_le_mul_left he (by norm_num)


theorem height_le_gaps (t : Weight 7) (i : Fin 7) : |height t i| ≤ 2 * ‖gaps t‖ := by
  cases i using Fin.cases with
  | zero => linarith [height_zero_le t, norm_nonneg (gaps t)]
  | succ j =>
    have h : |height t 0 - height t j.succ| ≤ ‖gaps t‖ := norm_le_pi_norm (gaps t) j
    rw [abs_le] at h ⊢
    constructor <;> linarith [abs_le.mp (height_zero_le t)]

theorem norm_le_gaps (t : Weight 7) : ‖t‖ ≤ 14 * ‖gaps t‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi : i.val + 1 ≤ 7 := i.isLt.trans (by decide : 7-1 < 7)
  have he := prefix_height t _ hi
  rw [extendWeight_interior] at he
  rw [← he, Real.norm_eq_abs, prefixSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 2 * ‖gaps t‖) (fun j hj => ?_)).trans ?_
  · have hj' : j < 7 := (Finset.mem_range.mp hj).trans_le hi
    rw [dite_eq_left hj']
    exact height_le_gaps _ _
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hh : ((i.val+1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast hi
    linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (gaps t))]

def rate (R : ℝ) (t : Weight 7) := R⁻¹ • gaps t

theorem rate_add (R : ℝ) (s t : Weight 7) : rate R (s+t) = rate R s + rate R t := by
  rw [rate, gaps_add, smul_add]
  rfl

theorem rate_diff {R : ℝ} (hR : 0 < R) (s t : Weight 7) :
    ‖rate R s - rate R t‖ ≤ 4 / R * ‖s-t‖ := by
  rw [rate, rate, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (gap_diff _ _) (by positivity)).trans_eq (by ring)

theorem rate_lower {R : ℝ} (hR : 0 < R) (s t : Weight 7) :
    ‖s-t‖ ≤ 14 * R * ‖rate R s - rate R t‖ := by
  rw [rate, rate, ← smul_sub, ← gaps_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (norm_le_gaps _).trans_eq (by field_simp)

end KLP.Prefix
