import Lengths.MotionHessian

/-! A bound independent of the length and shape of the middle tube. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Lengths.Hyp.MotionChart
open Curv
open scoped Curv.Cached

variable {m : Motion} {φ : V → V} (h : MotionChart m φ)
  {δ : ℝ} (hδ : 0 ≤ δ) (hs : m.Slow δ)
include h hδ hs

theorem quadratic_bound (t : ℝ) (a u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |changeHess m φ t a a u v| ≤ 2 * δ * ‖a‖ ^ 2 := by
  rw [h.hess_time_all, h.hess_formula t (transv0 a) (transv0 a),
    h.hess_time t (transv0 a), abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hu0 : |u 0| ≤ 1 := by simpa [hu] using norm_le_pi_norm u (0 : Fin 3)
  have hv0 : |v 0| ≤ 1 := by simpa [hv] using norm_le_pi_norm v (0 : Fin 3)
  have ha := hs t (transv a) (transv0 a)
  calc
    _ ≤ (1:ℝ)*1 * (2*(δ * ‖a‖ ^ 2)) := by
      apply mul_le_mul (mul_le_mul hu0 hv0 (abs_nonneg _) zero_le_one) _ (by positivity)
        (by norm_num)
      exact mul_le_mul_of_nonneg_left (ha.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_transv a) 2) hδ))
        (by norm_num)
    _ = _ := by ring

theorem hess_bound (t : ℝ) : ‖changeHess m φ t‖ ≤ 4 * δ := by
  have h0 : 0 ≤ 4 * δ := by positivity
  refine ContinuousLinearMap.opNorm_le_of_unit_norm h0 fun a ha =>
    ContinuousLinearMap.opNorm_le_of_unit_norm h0 fun b hb =>
    ContinuousLinearMap.opNorm_le_of_unit_norm h0 fun u hu =>
    ContinuousLinearMap.opNorm_le_of_unit_norm h0 fun v hv => ?_
  rw [Real.norm_eq_abs]
  have bound (x : V) (hx : ‖x‖ ≤ 2) : |changeHess m φ t x x u v| ≤ 8*δ := by
    refine (h.quadratic_bound hδ hs t x u v hu hv).trans ?_
    calc
      _ ≤ 2 * δ * 2^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity)
      _ = _ := by ring
  have hp := abs_le.mp (bound (a+b) ((norm_add_le _ _).trans (by rw [ha,hb]; norm_num)))
  have hn := abs_le.mp (bound (a-b) ((norm_sub_le _ _).trans (by rw [ha,hb]; norm_num)))
  simp only [map_add, map_sub, add_apply, sub_apply, h.hess_swap t b a] at hp hn
  rw [abs_le]
  constructor <;> linarith

end Lengths.Hyp.MotionChart
