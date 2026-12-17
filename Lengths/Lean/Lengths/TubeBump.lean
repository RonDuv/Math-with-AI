import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Lengths.TubeProduct

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Set
namespace Lengths.Hyp.Tube
open scoped Lengths.Curv.Cached
open Lengths.Curv (pullback jet)

/-! The fixed bump and its rescaled two-jet in a centered chart. -/

def bump (x : V) : ℝ := Real.smoothTransition (2 - 2 * (x ⬝ᵥ x))

theorem smooth_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (smooth_dot contDiff_id contDiff_id)))

theorem bump_zero {x : V} (h : 1 < ‖x‖) : bump x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [norm_sq_le_dot x]

theorem bump_one : ∀ᶠ x in 𝓝 (0 : V), bump x = 1 := by
  have hc : Continuous (fun x : V => x ⬝ᵥ x) :=
    (smooth_dot (n := ∞) contDiff_id contDiff_id).continuous
  have he : ∀ᶠ x in 𝓝 (0 : V), x ⬝ᵥ x < (1/2 : ℝ) :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp)
  exact he.mono fun _ hx => Real.smoothTransition.one_of_one_le (by linarith)

def Controls (K : ℝ) : Prop := ∀ x : V, ‖x‖ ≤ 1 → Bounds bump x K K K

theorem controls_exists : ∃ K : ℝ, 0 < K ∧ Controls K := by
  have hb := isCompact_closedBall (0 : V) 1
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ bump) := smooth_bump.fderiv_right (by simp)
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ bump)) := h₁.fderiv_right (by simp)
  obtain ⟨B,hd⟩ := hb.exists_bound_of_continuousOn h₁.continuous.continuousOn
  obtain ⟨C,hdd⟩ := hb.exists_bound_of_continuousOn h₂.continuous.continuousOn
  refine ⟨max 1 (max B C), lt_max_of_lt_left zero_lt_one, fun x hx => ?_⟩
  have hm : x ∈ Metric.closedBall (0 : V) 1 := by rwa [Metric.mem_closedBall, dist_zero_right]
  refine ⟨smooth_bump.contDiffAt, ?_, (hd _ hm).trans ((le_max_left _ _).trans
    (le_max_right _ _)), (hdd _ hm).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  rw [Real.norm_eq_abs, bump, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (Real.smoothTransition.le_one _).trans (le_max_left _ _)

theorem scale_second {Q : V → V} {p : V} (hQ : ContDiffAt ℝ ∞ Q p) (r : ℝ) :
    fderiv ℝ (fderiv ℝ (fun q => r • Q q)) p = r • fderiv ℝ (fderiv ℝ Q) p := by
  have he : fderiv ℝ (fun q => r • Q q) =ᶠ[𝓝 p] (fun q => r • fderiv ℝ Q q) :=
    (diff_near hQ).mono fun _ h => fderiv_fun_const_smul h r
  rw [he.fderiv_eq, fderiv_fun_const_smul (Curv.diffAt_of_smooth (Curv.smoothAt_deriv hQ))]

theorem scaled_bump {K r : ℝ} (hK : Controls K) (hr : 0 < r)
    {Q : V → V} (hQ : ContDiffAt ℝ ∞ Q 0) (h₀ : ‖Q 0‖ ≤ r)
    (h₁ : ‖fderiv ℝ Q 0‖ ≤ 3) (h₂ : ‖fderiv ℝ (fderiv ℝ Q) 0‖ ≤ 3) :
    Bounds (fun y => bump (r⁻¹ • Q y)) 0 K (K * (3/r)) (K * (3/r) + K * (3/r) * (3/r)) := by
  have hinv : ‖r⁻¹‖ ≤ r⁻¹ := by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have ha : ‖r⁻¹ • Q 0‖ ≤ 1 :=
    (smul_bound hinv h₀).trans (inv_mul_cancel₀ hr.ne').le
  have hf : ContDiffAt ℝ ∞ (fun q => r⁻¹ • Q q) 0 :=
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : V => r⁻¹) 0).smul hQ
  refine Bounds.comp (f := fun q => r⁻¹ • Q q) (p := 0) (d := 3/r) (e := 3/r)
    (hK _ ha) hf ?_ ?_
  · rw [fderiv_fun_const_smul (Curv.diffAt_of_smooth hQ), div_eq_inv_mul]
    exact smul_bound hinv h₁
  · rw [scale_second hQ, div_eq_inv_mul]
    exact smul_bound hinv h₂

end Lengths.Hyp.Tube

