import KLP.Exterior.Gauge
import KLP.Rows.Integral

/-! The excess of the singular-value functional over triangular
displacement. Its exponential gives a common integrable majorant. -/
open KLP.Haar KLP.Exterior MeasureTheory
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

theorem delta_sub (s t : Weight 7) : delta (s-t) = delta s - delta t := by
  rw [sub_eq_add_neg, delta_add, delta_neg, sub_eq_add_neg]

theorem delta_mono {s t : Weight 7} (h : s ≤ t) : delta s ≤ delta t :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by norm_num)

theorem delta_abs_le (s : Weight 7) : |delta s| ≤ 12 * ‖s‖ := by
  rw [delta, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hs : ∑ i, |s i| ≤ 6 * ‖s‖ := by
    calc
      _ ≤ ∑ _ : Fin (7-1), ‖s‖ :=
        Finset.sum_le_sum fun i _ => norm_le_pi_norm s i
      _ = _ := by simp
  linarith [Finset.abs_sum_le_sum_abs (fun i => s i) Finset.univ]

theorem norm_le_delta {s : Weight 7} (h : 0 ≤ s) :
    ‖s‖ ≤ delta s := by
  have hsum : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => h i
  rw [delta, two_mul]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg hsum hsum)).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (h i)]
  exact (Finset.single_le_sum (f := s) (fun j _ => h j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_right hsum)

theorem abs_delta_sub_le (s t : Weight 7) :
    |delta s - delta t| ≤ 12 * ‖s - t‖ := by
  rw [← delta_sub]
  exact delta_abs_le _

def defect (p : positive 7) := delta (kappa p.val) - delta (weight p)

theorem weight_le_profile (p : positive 7) : weight p ≤ kappa p.val := by
  rw [← sigma_positive p]
  exact sigma_le_kappa p.val _

theorem defect_nonneg (p : positive 7) : 0 ≤ defect p :=
  sub_nonneg.mpr (delta_mono (weight_le_profile p))

theorem dist_le_defect (p : positive 7) : ‖kappa p.val - weight p‖ ≤ defect p := by
  rw [defect, ← delta_sub]
  exact norm_le_delta (sub_nonneg.mpr (weight_le_profile p))

theorem continuous_defect : Continuous defect :=
  ((continuous_delta 7).comp (continuous_kappa.comp continuous_subtype_val)).sub
    ((continuous_delta 7).comp (continuous_weight 7))

theorem row_lower (t : Weight 7) (v : NCoords 7) :
    KLP.Rows.rows v + t ≤ kappa (a t * unipotent v).val := by
  have ht : (a t * unipotent v).val.transpose =
      (unipotent v).val.transpose * (a t).val := by
    apply Subtype.ext
    change ((a t).val.val * (unipotent v).val.val).transpose =
      (unipotent v).val.val.transpose * (a t).val.val
    rw [Matrix.transpose_mul, a_val, Matrix.diagonal_transpose]
  intro i
  have h := row_weight_le (a t * unipotent v).val i
  rw [ht, pPart_mul_right, weight_mul, weight_a] at h
  exact h

theorem row_delta_le (p : positive 7) : delta (KLP.Rows.rows (nAfter p)) ≤ defect p := by
  rw [defect, le_sub_iff_add_le, ← delta_add]
  apply delta_mono
  simpa only [a_nAfter] using row_lower (weight p) (nAfter p)

theorem row_majorant (c : ℝ) (hc : 0 ≤ c) (p : positive 7) :
    Real.exp (-c * defect p) ≤ KLP.Rows.rowDensity c (nAfter p) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (row_delta_le p) (neg_nonpos.mpr hc))

theorem row_integrable {c : ℝ} (hc : 1/2 < c) (t : Weight 7) :
    Integrable (fun v : NCoords 7 => Real.exp (-c * defect (a t * unipotent v))) := by
  refine (KLP.Rows.integrable_rows 7 hc).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact (continuous_const.mul
      (continuous_defect.comp (continuous_const.mul (continuous_unipotent 7)))).rexp.aestronglyMeasurable
  · intro v
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa only [nAfter_a_mul] using row_majorant c (by linarith) (a t * unipotent v)

end KLP.Shell
