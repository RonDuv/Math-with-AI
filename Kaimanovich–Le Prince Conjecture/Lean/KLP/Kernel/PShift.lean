import KLP.Kernel.BinBounds
import KLP.Kernel.ShellLip

/-! Translation regularity follows directly from the two first differences
in the kernel and the left modular factor of right Haar measure. -/

open KLP.Haar KLP.Shell MeasureTheory
open scoped KLP.Haar.Borel ENNReal

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

theorem integrable_leftP_move {E : Type*} [NormedAddCommGroup E]
    {f : positive 7 → E} (u : positive 7) (hf : Integrable f (rightP 7)) :
    Integrable (fun p => f (u*p)) (rightP 7) := by
  have hm : MeasurableEmbedding (u * ·) := (Homeomorph.mulLeft u).measurableEmbedding
  apply hm.integrable_map_iff.mp
  rw [map_rightP_left]
  exact hf.smul_measure ENNReal.ofReal_ne_top

def modRate : ℝ := Real.exp (12 * profileRate 2) * (12 * profileRate 2)

theorem modRate_nonneg : 0 ≤ modRate := by
  have := profileRate_nonneg (by norm_num : (0:ℝ) ≤ 2)
  unfold modRate
  positivity

theorem modular_diff {u : positive 7} (hu : inc u.val ≤ 1) :
    |1 - Real.exp (-delta (weight u))| ≤ modRate * inc u.val := by
  have hr := profileRate_nonneg (by norm_num : (0:ℝ) ≤ 2)
  have hm := (delta_abs_le _).trans (mul_le_mul_of_nonneg_left
    (small_weight hu) (by norm_num))
  have hle : -delta (weight u) ≤ 12 * profileRate 2 := by
    linarith [(abs_le.mp hm).1, mul_le_mul_of_nonneg_left hu hr]
  have h := exp_diff_le (Real.exp_le_exp.mpr (by positivity : (0:ℝ) ≤ 12 * profileRate 2))
    (Real.exp_le_exp.mpr hle)
  rw [Real.exp_zero, zero_sub, neg_neg] at h
  rw [modRate, mul_assoc, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)

def smoothRate (D : ℝ) := (modRate + 2) * (D * mass)

theorem smoothRate_nonneg {D : ℝ} (hD : 0 ≤ D) : 0 ≤ smoothRate D :=
  mul_nonneg (add_nonneg modRate_nonneg (by norm_num)) (mul_nonneg hD mass_nonneg)

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {R L D : ℝ}

theorem translate_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : G 7) {f : X → ZL2 Γ} (hf : Integrable f μ) :
    translate Γ g (∫ x, f x ∂μ) = ∫ x, translate Γ g (f x) ∂μ :=
  ((translate Γ g).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hf).symm

theorem integrable_translate_fun {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : G 7) {f : X → ZL2 Γ} (hf : Integrable f μ) :
    Integrable (fun x => translate Γ g (f x)) μ :=
  (translate Γ g).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hf

namespace KernelBound

variable {F : Z Γ → positive 7 → Z Γ → ℂ} (H : KernelBound R L D F)
  {A : Amplitude Γ} (he : ∀ p z, A.val p z = F z p (zAct z p.val))

include H he

theorem Pmove_amp (p : positive 7) {u : positive 7} (hu : inc u.val ≤ 1)
    (z : Z Γ) :
    ‖A.val (u*p) z - A.val p (zAct z u.val)‖ ≤ 2 * D * inc u.val * damped R L p := by
  rw [he, he, Subgroup.coe_mul, zAct_mul]
  let y := zAct (zAct z u.val) p.val
  have h1 : ‖F z (u*p) y - F z p y‖ ≤ D * damped R L p * inc u.val := by
    simpa only [Subgroup.coe_one, inc_one, zero_add, add_zero, zAct_one, mul_one] using
      H.diff z p y (g := 1) (v := 1) (h := 1) (by simp) hu (by simp) (by simp)
  have h2 : ‖F (zAct z u.val) p y - F z p y‖ ≤ D * damped R L p * inc u.val := by
    simpa only [Subgroup.coe_one, inc_one, add_zero, zAct_one, one_mul, mul_one] using
      H.diff z p y (g := u.val) (u := 1) (v := 1) (h := 1) hu (by simp) (by simp) (by simp)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F z p y) _).trans ?_
  rw [norm_sub_rev (F z p y)]
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem Pmove_atP (p : positive 7) {u : positive 7} (hu : inc u.val ≤ 1)
    (v : ZL2 Γ) :
    ‖A.atP (u*p) v - translate Γ u.val (A.atP p v)‖ ≤
      2 * D * inc u.val * ‖v‖ * damped R L p := by
  rw [mul_right_comm _ ‖v‖, ← LinearIsometryEquiv.norm_map (translate Γ (u*p).val) v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hm := (zAct_preserving Γ u.val).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (A.atP (u*p) v) (translate Γ u.val (A.atP p v)),
    A.atP_ae (u*p) v, translate_ae Γ u.val (A.atP p v), hm.ae (A.atP_ae p v),
    translate_ae Γ (u*p).val v] with z h0 h1 h2 h3 h4
  rw [h0, Pi.sub_apply, h1, h2, h3, h4, Subgroup.coe_mul, zAct_mul, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (H.Pmove_amp he p hu z) (norm_nonneg _)

theorem Pmove_compensated (hL : 0 < L) (v : ZL2 Γ) {u : positive 7} (hu : inc u.val ≤ 1) :
    ‖Real.exp (-delta (weight u)) • A.op v - translate Γ u.val (A.op v)‖ ≤
      2 * D * inc u.val * ‖v‖ * mass := by
  have hv := A.integrable_atP v
  rw [A.op_apply, ← integral_rightP_left u (fun p => A.atP p v),
    translate_integral _ hv, ← integral_sub (integrable_leftP_move u hv)
      (integrable_translate_fun _ hv)]
  have hd := H.pos
  have hi := inc_nonneg u.val
  refine (norm_integral_le_of_norm_le
    ((integrable_damped R hL).const_mul (2 * D * inc u.val * ‖v‖))
    (.of_forall fun p => H.Pmove_atP he p hu v)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_damped R hL) (by positivity)

theorem Pmove (hL : 0 < L) (v : ZL2 Γ) (u : positive 7) (hu : inc u.val ≤ 1) :
    ‖A.op v - translate Γ u.val (A.op v)‖ ≤ smoothRate D * ‖v‖ * inc u.val := by
  have ha := norm_op_of_damped hL H.pos.le (H.amplitude_bound he)
  have hb := (A.op.le_opNorm v).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hm : ‖A.op v - Real.exp (-delta (weight u)) • A.op v‖ ≤
      (modRate * inc u.val) * (D * mass * ‖v‖) := by
    have he (a : ℝ) : A.op v - a • A.op v = (1-a) • A.op v := by rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (modular_diff hu) hb (norm_nonneg _)
      (mul_nonneg modRate_nonneg (inc_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hm (H.Pmove_compensated he hL v hu)).trans_eq (by unfold smoothRate; ring))

omit he H in
theorem walk_Pmove {C : Cutoffs Γ} {w : Walk Γ R L} {τ : positive 7 →* ℂ}
    (H : KernelBound R L D (C.kernel τ w.p)) (hτ : Continuous τ) (v : ZL2 Γ)
    (u : positive 7) (hu : inc u.val ≤ 1) :
    ‖(walkAmp C w hτ).op v - translate Γ u.val ((walkAmp C w hτ).op v)‖ ≤
      smoothRate D * ‖v‖ * inc u.val :=
  H.Pmove (walkAmp_val _ _ _) w.L_pos v u hu

end KernelBound
end KLP.Kernel
