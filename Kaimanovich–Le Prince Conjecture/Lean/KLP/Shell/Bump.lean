import KLP.Shell.Profile
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The fixed smooth cutoff on the six prefix coordinates. -/
open Set Topology KLP.Haar
open scoped ContDiff NNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

def bump (t : Weight 7) : ℝ := ∏ i, Real.smoothTransition (2 * (1 - (t i)^2))

theorem bump_nonneg (t : Weight 7) : 0 ≤ bump t :=
  Finset.prod_nonneg (fun _ _ => Real.smoothTransition.nonneg _)

theorem bump_le_one (t : Weight 7) : bump t ≤ 1 := by
  exact Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
    (fun _ _ => Real.smoothTransition.le_one _)

theorem bump_pos (t : Weight 7) : 0 < bump t ↔ ‖t‖ < 1 := by
  rw [pi_norm_lt_iff zero_lt_one]
  constructor
  · intro ht i
    rw [Real.norm_eq_abs]
    by_contra! hi
    have h : 1 ≤ t i ^ 2 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one hi 2
    have hz : bump t = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (Real.smoothTransition.zero_of_nonpos
        (show 2 * (1 - t i ^ 2) ≤ 0 by linarith))
    exact ht.ne' hz
  · intro ht
    refine Finset.prod_pos (fun i _ => Real.smoothTransition.pos_of_pos ?_)
    have h := ht i
    rw [Real.norm_eq_abs, abs_lt] at h
    nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]

theorem bump_eq_one {t : Weight 7} (ht : ‖t‖ ≤ 1 / 2) : bump t = 1 := by
  refine Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le ?_
  have h := (norm_le_pi_norm t i).trans ht
  rw [Real.norm_eq_abs, abs_le] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]

theorem bump_rev (t : Weight 7) : bump (fun i => t i.rev) = bump t :=
  Equiv.prod_comp Fin.revPerm (fun i => Real.smoothTransition (2 * (1 - (t i)^2)))

theorem smooth_bump : ContDiff ℝ ∞ bump := by
  unfold bump
  refine contDiff_prod (fun i _ => Real.smoothTransition.contDiff.comp ?_)
  exact contDiff_const.mul (contDiff_const.sub ((contDiff_apply ℝ (fun _ : Fin (7 - 1) => ℝ) i).pow 2))

theorem compact_bump : HasCompactSupport bump := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Weight 7) 1) (fun t ht => ?_)
  have h := (bump_pos t).mp (lt_of_le_of_ne (bump_nonneg t) (Ne.symm ht))
  simpa only [Metric.mem_closedBall, dist_zero_right] using h.le

theorem lipschitz_bump : ∃ C, LipschitzWith C bump :=
  smooth_bump.lipschitzWith_of_hasCompactSupport compact_bump (by simp)

end KLP.Shell
