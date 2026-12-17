import KLP.Kernel.Triangular
import KLP.Sampling.Terminal

/-! Uniform compact regions for terminal and diagonal integration. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel Set MeasureTheory
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Sampling

def sizeCost := Real.log (2 * profileRate 1 + 1)

theorem sizeCost_nonneg : 0 ≤ sizeCost := by
  refine Real.log_nonneg ?_
  linarith [profileRate_nonneg (by norm_num : (0:ℝ) ≤ 1)]

theorem size_of_kappa {g : G 7} {b : ℝ} (h : ‖kappa g‖ ≤ b) : size g ≤ Real.exp b := by
  refine (size_le_iff (Real.exp_pos _).le).mpr fun i j => (gauge.entry _ _ _).trans ?_
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((norm_le_pi_norm _ _).trans h))

private theorem kappa_item {g : G 7} {b : ℝ} (hb : 0 ≤ b)
    (h : size g ≤ Real.exp b) (i : Index) : kappa g i ≤ sizeCost + 6*b := by
  have h1 := Real.one_le_exp_iff.mpr hb
  have hu := exp_kappa_upper h1 h i
  have hi : inc g ≤ 2 * Real.exp b := by
    refine (norm_sub_le (flat g) (flat 1)).trans ?_
    change size g + size 1 ≤ _
    linarith [size_one]
  have hr := profileRate_nonneg (Real.exp_pos b).le
  apply Real.exp_le_exp.mp
  have h6 : Real.exp (6*b) = Real.exp b ^ 6 := by simpa using Real.exp_nat_mul b 6
  have h0 := profileRate_nonneg (by norm_num : (0:ℝ) ≤ 1)
  rw [Real.exp_add, sizeCost, Real.exp_log (by positivity), add_mul, one_mul]
  have he : profileRate (Real.exp b) * (2*Real.exp b) =
      2 * profileRate 1 * Real.exp (6*b) := by
    rw [h6,profileRate,profileRate]
    ring
  have he' := mul_le_mul_of_nonneg_left hi hr
  rw [he] at he'
  linarith [Real.one_le_exp_iff.mpr (show 0 ≤ 6*b by positivity)]

theorem kappa_of_size {g : G 7} {b : ℝ} (hb : 0 ≤ b)
    (h : size g ≤ Real.exp b) : ‖kappa g‖ ≤ sizeCost + 6*b := by
  have h0 := sizeCost_nonneg
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hx := gauge.mul_le g g⁻¹ i
  rw [mul_inv_cancel, kappa_inv] at hx
  have hy := weight_le_profile (1 : positive 7) i
  rw [weight_one,Pi.zero_apply,Subgroup.coe_one] at hy
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith [kappa_item hb h i.rev],kappa_item hb h i⟩

theorem kappa_subadd (g h : G 7) :
    ‖kappa (g*h)‖ ≤ ‖kappa g‖ + ‖kappa h‖ := by
  exact (norm_le_norm_sub_add _ (kappa h)).trans (add_le_add (gauge.mul_left _ _) le_rfl)

def pRegion (b : ℝ) := {p : positive 7 | ‖kappa p.val‖ ≤ b}

theorem gRegion_compact (b : ℝ) : IsCompact {g : G 7 | ‖kappa g‖ ≤ b} :=
  (compact_size (Real.exp b)).of_isClosed_subset
    (isClosed_le continuous_kappa.norm continuous_const) (fun _ h => size_of_kappa h)

theorem pRegion_compact (b : ℝ) : IsCompact (pRegion b) :=
  (positive_closed 7).isClosedEmbedding_subtypeVal.isCompact_preimage (gRegion_compact b)

theorem pRegion_measurable (b : ℝ) : MeasurableSet (pRegion b) :=
  (pRegion_compact b).measurableSet

theorem pRegion_size {p : positive 7} {b : ℝ} (h : p ∈ pRegion b) :
    size p.val ≤ Real.exp b ∧ size p.val⁻¹ ≤ Real.exp b :=
  ⟨size_of_kappa h,size_of_kappa ((gauge.inv_norm _).trans_le h)⟩

private theorem compensated_le {b : ℝ} (hb : 0 ≤ b) {p : positive 7}
    (hp : p ∈ pRegion b) :
    Real.exp (-(1+13*b)) ≤ compensated (envelope 0 1) p := by
  have hw : ‖weight p‖ ≤ b := by
    rw [← sigma_positive]
    exact (sigma_bound _ _).trans hp
  have hs := scale_lower hb le_rfl (by norm_num : (1:ℝ) ≤ 1)
    (by simpa using (show ‖weight p‖ ≤ 1 + 0 + b by linarith) :
      ‖weight p - (0:Weight 7)‖ ≤ 1+0+b)
  have hr := row_majorant (3/4) (by norm_num) p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul hs hr (Real.exp_pos _).le (core_pos _).le)
    (Real.exp_pos (-delta (weight p))).le)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hd := (le_abs_self _).trans (delta_abs_le (kappa p.val))
  have hn := defect_nonneg p
  change ‖kappa p.val‖ ≤ b at hp
  unfold defect at *
  linarith

theorem pRegion_mass {b : ℝ} (hb : 0 ≤ b) :
    (rightP 7).real (pRegion b) ≤ mass * Real.exp (1+13*b) := by
  have hi := compensated_integrable (envelope_integrable 0 (by norm_num : (0:ℝ) < 1))
  have hn (p : positive 7) : 0 ≤ compensated (envelope 0 1) p :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (core_pos _).le (Real.exp_pos _).le)
  have : IsFiniteMeasure ((rightP 7).restrict (pRegion b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (pRegion_compact b).measure_lt_top⟩
  have hi₁ : (∫ _ in pRegion b, Real.exp (-(1+13*b)) ∂rightP 7) ≤
      ∫ p, compensated (envelope 0 1) p ∂rightP 7 := by
    refine (setIntegral_mono_on (integrable_const _) hi.restrict
      (pRegion_measurable _) (fun _ hp => compensated_le hb hp)).trans ?_
    exact setIntegral_le_integral hi (.of_forall hn)
  rw [setIntegral_const,smul_eq_mul,compensated_integral,
    envelope_integral 0 (by norm_num),one_pow,one_mul,Real.exp_neg,← div_eq_mul_inv] at hi₁
  exact (div_le_iff₀ (Real.exp_pos _)).mp hi₁

theorem height_abs_le (t : Weight 7) (i : Fin 7) : |height t i| ≤ 2*‖t‖ := by
  have h : height (0:Weight 7) i = 0 := by
    have ht := height_add (0:Weight 7) 0 i
    rw [zero_add] at ht
    linarith
  simpa only [h,sub_zero] using height_bound t 0 i

theorem logRatio_le {t : Weight 7} (ht : ‖t‖ ≤ 1) (i : Fin 7) : |logRatio i t| ≤ 4 := by
  exact (abs_sub _ _).trans (by linarith [height_abs_le t i,height_abs_le t 0])

def shiftCost := sizeCost + 12

theorem shiftCost_pos : 0 < shiftCost := by unfold shiftCost; linarith [sizeCost_nonneg]

theorem diagonal_kappa {t : Weight 7} (ht : ‖t‖ ≤ 1) :
    ‖kappa (a t).val‖ ≤ shiftCost := by
  refine (kappa_of_size (b := 2) (by norm_num) ?_).trans_eq (by unfold shiftCost; norm_num)
  refine (size_le_iff (Real.exp_pos _).le).mpr fun i j => ?_
  rw [a_val,Matrix.diagonal_apply]
  split
  · rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    linarith [height_abs_le t i,le_abs_self (height t i)]
  rw [abs_zero]
  exact (Real.exp_pos _).le

theorem shifted_region {t : Weight 7} (ht : ‖t‖ ≤ 1) {p : positive 7} {b : ℝ}
    (hp : p ∈ pRegion b) : (a t)⁻¹ * p ∈ pRegion (b+shiftCost) := by
  refine (kappa_subadd _ _).trans ?_
  rw [Subgroup.coe_inv,gauge.inv_norm,add_comm b]
  exact add_le_add (diagonal_kappa ht) hp

theorem unipotent_kappa {b : ℝ} (hb : 0 ≤ b) {v : NCoords 7}
    (hv : ‖v‖ ≤ 2*Real.exp b) : ‖kappa (unipotent v).val‖ ≤ shiftCost + 6*b := by
  refine (kappa_of_size (show 0 ≤ 2+b by linarith) ?_).trans_eq (by unfold shiftCost; ring)
  rw [Real.exp_add]
  have he : 3 * Real.exp b ≤ Real.exp 2 * Real.exp b :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 2]) (Real.exp_pos _).le
  exact (size_le_inc _).trans (by linarith [inc_unipotent v, Real.one_le_exp_iff.mpr hb])

end KLP.Sampling
