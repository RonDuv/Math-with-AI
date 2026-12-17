import KLP.Products.Size
import KLP.Shell.Bounds
import KLP.Exterior.Good
import KLP.Energy.Angular

/-! At a good output each coefficient can be estimated using only the
last step and a positive Fourier kernel. -/
open KLP.Haar KLP.Exterior KLP.Energy MeasureTheory Set
open scoped KLP.Haar.Borel Classical
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

def goodOut (g : G 7) := act g⁻¹ ⁻¹' good g

theorem goodOut_closed (g : G 7) : IsClosed (goodOut g) :=
  (good_closed g).preimage (continuous_act _)

theorem goodOut_act (g : G 7) : act g ⁻¹' goodOut g = good g := by
  ext x
  simp only [goodOut, mem_preimage, ← act_mul, inv_mul_cancel, act_one]

theorem goodOut_defect {g : G 7} {k : rotations 7} (hk : k ∈ goodOut g) :
    dOut g k ≤ 12 * Real.log 2 := by
  rw [dOut, tOut_input, ← delta_sub]
  refine (le_abs_self _).trans ((delta_abs_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine (pi_norm_le_iff_of_nonneg (Real.log_nonneg (by norm_num))).mpr fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (sigma_le_kappa _ _ i))]
  exact hk i

def testCost (C a : ℝ) := C * Real.exp (12 * Real.log 2) / ((Energy.window a).real univ / 2)

variable {Γ : Subgroup (G 7)} {R L C a : ℝ} {w : Walk Γ R L}

theorem testCost_nonneg (hC : 0 ≤ C) (a : ℝ) : 0 ≤ testCost C a :=
  div_nonneg (mul_nonneg hC (Real.exp_pos _).le)
    (div_nonneg measureReal_nonneg (by norm_num))

theorem last_factor (hb : Bounds w C) (ha : 0 < a) (hw : 24*a*(7*R) ≤ L)
    (h s : G 7) (hs : s ∈ w.S) (k : rotations 7) (hk : k ∈ goodOut (h*s)) :
    w.p s * Real.exp (delta (kappa (h*s))) ≤
      testCost C a * (L^6)⁻¹ * (jacobian h k).toReal *
        kernel a L (tOut (h*s) k - tOut h k) := by
  have hker : (Energy.window a).real univ / 2 ≤ kernel a L (tOut (h*s) k - tOut h k) := by
    apply kernel_lower w.L_pos
    rw [tOut_mul, add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left ((norm_tOut_le _ _).trans (w.step_size hs))
      (by positivity)).trans hw
  have hc := hb.pos
  have hl := w.L_pos
  refine (mul_le_mul_of_nonneg_right (hb.envelope_bound _) (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hker
    (mul_nonneg (mul_nonneg (testCost_nonneg hc.le _) (by positivity)) ENNReal.toReal_nonneg))
  have hn := goodOut_defect hk
  rw [dOut, tOut_mul, delta_add] at hn
  have he : -delta (kappa s) + delta (kappa (h*s)) ≤ 12 * Real.log 2 + delta (tOut h k) := by
    linarith [delta_mono (tOut_le s (act h⁻¹ k))]
  have hm := Energy.window_pos ha
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)).trans_eq ?_
  rw [Real.exp_add, testCost, jacobian_eq_exp, tOut]
  field_simp


theorem last_step (hb : Bounds w C) (ha : 0 < a) (hw : 24*a*(7*R) ≤ L)
    (n : ℕ) (g : G 7) (k : rotations 7) (hk : k ∈ goodOut g) :
    w.coeff (n+1) g * Real.exp (delta (kappa g)) ≤
      testCost C a * (L^6)⁻¹ *
      ∑ h ∈ w.products n, w.term n h k * kernel a L (tOut g k - tOut h k) := by
  rw [w.coeff_step, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases hs : h⁻¹*g ∈ w.S
  · rw [ite_eq_left hs, mul_assoc]
    have hp := last_factor hb ha hw h _ hs k (by rwa [mul_inv_cancel_left])
    rw [mul_inv_cancel_left] at hp
    refine (mul_le_mul_of_nonneg_left hp (w.coeff_nonneg _ _)).trans_eq ?_
    rw [Walk.term]
    ring
  · rw [ite_eq_right hs, zero_mul]
    exact mul_nonneg (mul_nonneg (testCost_nonneg hb.pos.le _) (by positivity))
      (mul_nonneg (w.term_nonneg _ _ _) (kernel_nonneg _ _ _))

end KLP.Shell
