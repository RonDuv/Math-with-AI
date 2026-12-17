import KLP.Shell.Envelope

/-! Uniform control under left thickening in the ambient group. -/
open KLP.Haar KLP.Exterior MeasureTheory
open scoped QuotientGroup KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

theorem sigma_bound (g : G 7) (k : rotations 7) :
    ‖sigma g k‖ ≤ ‖kappa g‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have ht (x : G 7) (l : rotations 7) : sigma x l i ≤ ‖kappa x‖ :=
    (sigma_le_kappa _ _ _).trans ((le_abs_self _).trans (norm_le_pi_norm _ _))
  have h := ht g⁻¹ (act g k)
  rw [sigma_inverse, Pi.neg_apply, gauge.inv_norm] at h
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨neg_le.mp h, ht g k⟩

theorem profile_pPart (x : G 7) : kappa (pPart x).val = kappa x :=
  (kappa_mul_left (kPart x) (pPart x).val).symm.trans (congrArg kappa (factor _))

namespace View

theorem proj_delta (w : View) (x : G 7) :
    delta (kappa (w.proj x).val) = delta (kappa x) := by
  cases w
  · rw [proj, profile_pPart]
  · rw [proj, Subgroup.coe_inv, gauge.delta_inv, profile_pPart]

theorem weight_move (w : View) (y x : G 7) :
    ‖weight (w.proj (y*x)) - weight (w.proj x)‖ ≤ ‖kappa y‖ := by
  have he : weight (pPart (y*x)) = sigma y (kPart x) + weight (pPart x) := by
    rw [pPart_comp, weight_mul]
    rfl
  cases w
  · rw [proj, he, add_sub_cancel_right]
    exact sigma_bound _ _
  · rw [proj, weight_inv, weight_inv, he, neg_sub_neg, add_comm (sigma y (kPart x)), sub_add_cancel_left, norm_neg]
    exact sigma_bound _ _

theorem defect_move (w : View) (y x : G 7) :
    |defect (w.proj (y*x)) - defect (w.proj x)| ≤ 24 * ‖kappa y‖ := by
  have hk := (abs_delta_sub_le (kappa (y*x)) (kappa x)).trans
    (mul_le_mul_of_nonneg_left (gauge.mul_left x y) (by norm_num))
  have ht := (abs_delta_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left (w.weight_move y x) (by norm_num))
  rw [defect, defect, proj_delta, proj_delta, abs_sub_le_iff]
  constructor <;> linarith [abs_sub_le_iff.mp hk, abs_sub_le_iff.mp ht]

def penalty (w : View) (x : G 7) : ℝ :=
  Real.exp (-w.cost (weight (w.proj x)) - 7/8 * defect (w.proj x))

def admissible (w : View) (b : Weight 7) (L : ℝ) (x : G 7) : Prop :=
  ‖weight (w.proj x) - b‖ ≤ L + defect (w.proj x)

theorem test_lower (w : View) {b : Weight 7} {B L : ℝ} (hL : 1 ≤ L)
    {x y : G 7} (hx : w.admissible b L x) (hy : ‖kappa y‖ ≤ B) :
    Real.exp (-31 * B - 1) * w.penalty x ≤ w.test b L (y*x) := by
  have hc := (w.cost_diff _ _).trans
    (mul_le_mul_of_nonneg_left (w.weight_move y x |>.trans hy) (by norm_num))
  have hd := (w.defect_move y x).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  have hb : 0 ≤ B := (norm_nonneg _).trans hy
  have ht : ‖weight (w.proj (y*x)) - b‖ ≤ L + defect (w.proj x) + B := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (weight (w.proj x)) _).trans
      ((add_le_add ((w.weight_move y x).trans hy) hx).trans_eq (add_comm ..))
  have hs := scale_lower hb (defect_nonneg _) hL ht
  have hr := row_majorant (3/4) (by norm_num) (w.proj (y*x))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul hs hr (Real.exp_pos _).le (core_pos _).le)
    (Real.exp_pos (-w.cost (weight (w.proj (y*x))))).le)
  rw [penalty, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [abs_sub_le_iff.mp hd, abs_sub_le_iff.mp hc]

end View
end KLP.Shell
