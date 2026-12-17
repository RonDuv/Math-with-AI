import KLP.Haar.Weights
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! A slow, positive majorant on the space of prefix weights. -/
open KLP.Haar MeasureTheory
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

def core (t : Weight 7) : ℝ := (1 + ‖t‖) ^ (-(8:ℝ))

theorem finite_core : Integrable core :=
  integrable_one_add_norm (by norm_num [Weight])

theorem core_pos (t : Weight 7) : 0 < core t := Real.rpow_pos_of_pos (by positivity) _

theorem continuous_core : Continuous core :=
  ((continuous_const (y := (1:ℝ))).add continuous_norm).rpow_const (fun x =>
    Or.inl (show 1 + ‖x‖ ≠ 0 by positivity))

theorem core_lower (x : Weight 7) : Real.exp (-8 * ‖x‖) ≤ core x := by
  rw [core, Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ‖x‖ by positivity)]

def scale (b : Weight 7) (L : ℝ) (t : Weight 7) :=
  core ((64 * L)⁻¹ • (t-b))

theorem continuous_scale (b : Weight 7) (L : ℝ) : Continuous (scale b L) :=
  continuous_core.comp ((continuous_id.sub (continuous_const (y := b))).const_smul ((64 * L)⁻¹))

theorem integrable_scale (b : Weight 7) {L : ℝ} (hL : 0 < L) : Integrable (scale b L) := by
  have hi := finite_core.comp_smul (show (64 * L)⁻¹ ≠ 0 by positivity)
  have hm := measurePreserving_add_right (volume : Measure (Weight 7)) (-b)
  change Integrable (fun t => core ((64 * L)⁻¹ • (t-b)))
  simpa only [ Function.comp_def, sub_eq_add_neg] using hm.integrable_comp_of_integrable hi

def core_mass : ℝ := 64 ^ 6 * ∫ x, core x

theorem core_mass_nonneg : 0 ≤ core_mass :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => (core_pos _).le)

theorem integral_scale (b : Weight 7) {L : ℝ} (hL : 0 < L) :
    (∫ t, scale b L t) = L ^ 6 * core_mass := by
  have hd : Module.finrank ℝ (Weight 7) = 6 := by simp [Weight]
  unfold scale
  rw [ integral_sub_right_eq_self (fun t => core ((64 * L)⁻¹ • t)) b,
    Measure.integral_comp_inv_smul_of_nonneg volume core (by positivity : 0 ≤ 64 * L),
    smul_eq_mul, hd, core_mass]
  ring

theorem scale_lower {B D L : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 1 ≤ L)
    {b t : Weight 7} (h : ‖t-b‖ ≤ L + D + B) :
    Real.exp (-(1 + D + B) / 8) ≤ scale b L t := by
  refine le_trans ?_ (core_lower _)
  have h0 : 0 < L := by linarith
  rw [Real.exp_le_exp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (64*L)⁻¹)]
  field_simp
  nlinarith

end KLP.Shell
