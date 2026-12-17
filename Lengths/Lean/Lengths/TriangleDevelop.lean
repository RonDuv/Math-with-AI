import Lengths.TriangleFrames
import Lengths.Develop

/-!
# The three end heights and involutions satisfy the development hypotheses
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Real
namespace Lengths.Hyp.Triangle

def τ (i : Fin 3) (x : V) : ℝ := tau ((E i).symm.act x)

def R (D : ℝ) (i : Fin 3) : Frame := (E i).comp ((face D).comp (E i).symm)

theorem R_act (D : ℝ) (i : Fin 3) (x : V) :
    (R D i).act x = (E i).act ((face D).act ((E i).symm.act x)) := by
  rw [R, Frame.comp_act, Frame.comp_act, Function.comp_apply, Function.comp_apply]

theorem R_local (D : ℝ) (i : Fin 3) (x : V) :
    (R D i).act ((E i).act x) = (E i).act ((face D).act x) := by
  rw [R_act, Frame.symm_act_act]

theorem R_invol (D : ℝ) (i : Fin 3) : Function.Involutive (R D i).act := by
  intro x
  rw [R_act D i x, R_local, face_inv D _, Frame.act_symm_act]

theorem τ_cont (i : Fin 3) : Continuous (τ i) :=
  (smooth_tau (n := ∞)).continuous.comp ((E i).symm.diff.continuous)

theorem τ_reflect (D : ℝ) (i : Fin 3) (x : V) :
    τ i ((R D i).act x) = 2 * D - τ i x := by
  rw [τ, R_act, Frame.symm_act_act, face_tau, τ]

theorem τ_E (i : Fin 3) (x : V) : τ i ((E i).act x) = tau x := by
  rw [τ, Frame.symm_act_act]

private theorem sinh_large {t : ℝ} (ht : 1 < t) : cosh t / 2 < sinh t := by
  have he : 3 < exp (2 * t) := by linarith [add_one_le_exp (2 * t)]
  have hratio : 3 * exp (-t) < exp t := by
    have h := mul_lt_mul_of_pos_right he (exp_pos (-t))
    rwa [← exp_add, show 2 * t + -t = t by ring] at h
  rw [Real.cosh_eq, Real.sinh_eq]
  linarith

theorem zCoord_of_height (i : Fin 3) (x : V) (h : 1 < τ i x) : time x / 2 < zCoord i x := by
  rw [← time_E_symm i x, zCoord]
  let p := (E i).symm.act x
  change time p / 2 < p 0
  change 1 < tau p at h
  conv_lhs => rw [← cyl_tau p, time_cyl]
  conv_rhs => rw [← cyl_tau p, cyl_0]
  rw [mul_div_assoc]
  exact mul_lt_mul_of_pos_left (sinh_large h) (rad_pos _ _)

theorem heights_separated (i j : Fin 3) (x : V)
    (hi : 1 < τ i x) (hj : 1 < τ j x) : i = j :=
  zCoord_separated i j x (zCoord_of_height i x hi) (zCoord_of_height j x hj)

theorem other_height_le (i j : Fin 3) (x : V) (hne : i ≠ j)
    (hi : 1 < τ i x) : τ j x ≤ 1 :=
  le_of_not_gt fun hj => hne (heights_separated i j x hi hj)

private theorem two_le_cosh_two : 2 ≤ cosh 2 := by
  have he : 4 ≤ exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [add_one_le_exp 1]
  rw [Real.cosh_eq]
  linarith [exp_pos (-2)]

theorem cosh_decrease {D t : ℝ} (hD : 1 ≤ D) (ht : D + 1 < t) :
    2 * cosh (2 * D - t) ≤ cosh t := by
  have he : |2 * D - t| + 2 ≤ t := by
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith
  have hm : cosh (|2 * D - t| + 2) ≤ cosh t := by
    rw [cosh_le_cosh, abs_of_nonneg (show 0 ≤ |2 * D - t| + 2 by positivity)]
    exact he.trans (le_abs_self _)
  apply le_trans _ hm
  rw [cosh_add, cosh_abs]
  have hmul := mul_le_mul_of_nonneg_left two_le_cosh_two (cosh_pos (2 * D - t)).le
  have hnn := mul_nonneg (sinh_nonneg_iff.mpr (abs_nonneg (2 * D - t)))
    (sinh_nonneg_iff.mpr (show (0 : ℝ) ≤ 2 by norm_num))
  linarith

theorem face_decrease {D : ℝ} (hD : 1 ≤ D) (x : V) (ht : D + 1 < tau x) :
    2 * time ((face D).act x) ≤ time x := by
  conv_lhs => rw [← cyl_tau x, face_cyl, time_cyl]
  conv_rhs => rw [← cyl_tau x, time_cyl]
  rw [rad_swap (x 2) (x 1), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cosh_decrease hD ht) (rad_pos _ _).le

theorem time_decrease {D : ℝ} (hD : 1 ≤ D) (i : Fin 3) (x : V) (ht : D + 1 < τ i x) :
    2 * time ((R D i).act x) ≤ time x := by
  rw [R_act, time_E]
  simpa only [time_E_symm] using face_decrease hD ((E i).symm.act x) ht

theorem developData {D : ℝ} (hD : 3 ≤ D) :
    DevelopData (R D) τ D (fun x => log (time x)) where
  continuous := τ_cont
  invol := R_invol D
  reflect := τ_reflect D
  separated i j x hi hj := heights_separated i j x (by linarith) (by linarith)
  lower x := log_nonneg (one_le_time x)
  descent := by
    refine ⟨log 2, log_pos (by norm_num), ?_⟩
    intro i x ht
    have h := time_decrease (show 1 ≤ D by linarith) i x ht
    rw [add_comm, ← log_mul (by norm_num : (2 : ℝ) ≠ 0) (time_pos _).ne']
    exact log_le_log (mul_pos (by norm_num) (time_pos _)) h

end Lengths.Hyp.Triangle
