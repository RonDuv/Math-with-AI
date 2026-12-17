import Lengths.MotionChart

/-! Replace a tensor by one for which the prescribed velocity has dual dt.
The operation is exact at each point. Only the difference will need localization. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Hyp
open Curv
open scoped Curv.Cached

def erase (w : V) : Endo := ContinuousLinearMap.id ℝ V - dt.smulRight w

theorem erase_apply (w v : V) : erase w v = v - v 0 • w := rfl
theorem erase_e (v : V) : erase e v = transv v := rfl

namespace Motion

variable (m : Motion)
def changeMetric (g : Field) : Field := fun p =>
    (dt.smulRight dt + (g p).bilinearComp (erase (m.W p)) (erase (m.W p))) - g p

theorem change_apply (g : Field) (p u v : V) :
    m.changeMetric g p u v = u 0 * v 0 +
      g p (u - u 0 • m.W p) (v - v 0 • m.W p) - g p u v := rfl

theorem change_dual (g : Field) (p v : V) :
    (g + m.changeMetric g) p (m.W p) v = v 0 := by
  simp only [Pi.add_apply, add_apply, change_apply, W_time, one_mul, one_smul, sub_self,
    map_zero, zero_apply, add_zero, add_sub_cancel]

theorem change_symm {g : Field} (hs : Curv.Symmetric g) : Curv.Symmetric (m.changeMetric g) := by
  intro p u v
  rw [change_apply, change_apply, hs p u v, hs p (u - u 0 • m.W p), mul_comm]

theorem change_smooth {g : Field} (hs : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (m.changeMetric g) := by
  have hc (a : V) : ContDiff ℝ ∞ (fun p => a - a 0 • m.W p) :=
    contDiff_const.sub (m.W_smooth.const_smul (a 0))
  refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
  exact (contDiff_const.add ((hs.clm_apply (hc u)).clm_apply (hc v))).sub
    ((hs.clm_apply contDiff_const).clm_apply contDiff_const)

theorem change_zero {g : Field} (hs : Curv.Symmetric g) {p : V}
    (hd : ∀ u, g p (m.W p) u = u 0) : m.changeMetric g p = 0 := by
  ext u v
  rw [m.change_apply]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hd, hs p u (m.W p),
    m.W_time, zero_apply]
  ring

theorem change_flip {g : Field}
    (h : ∀ p u v, g (flip p) (flip u) (flip v) = g p u v) (p u v : V) :
    m.changeMetric g (flip p) (flip u) (flip v) = m.changeMetric g p u v := by
  have hz (a : V) : flip a 0 = a 0 := rfl
  rw [change_apply, change_apply, hz, hz, m.flip_W, ← map_smul, ← map_sub,
    ← map_smul, ← map_sub, h, h]

theorem erase_d (t : ℝ) (a v : V) :
    fderiv ℝ (fun p => v - v 0 • m.W p) (axis t) a = -(v 0 • m.S t a) := by
  have hd := diffAt_of_smooth (m.W_smooth.contDiffAt (x := axis t))
  rw [fderiv_const_sub, fderiv_fun_const_smul hd, neg_apply, smul_apply, m.W_diff]

end Motion

namespace MotionChart
variable {m : Motion} {φ : V → V} (h : MotionChart m φ)
include h

theorem change_on_axis (t : ℝ) : m.changeMetric (pullback base φ) (axis t) = 0 := by
  apply m.change_zero (base_metric.symm.pullback φ)
  intro v
  rw [h.G_axis, m.W_axis, e_dot]

theorem change_d_axis (t : ℝ) :
    fderiv ℝ (m.changeMetric (pullback base φ)) (axis t) = 0 := by
  let g := pullback base φ
  let p := axis t
  have dg : DifferentiableAt ℝ g p := diffAt_of_smooth h.smooth_G.contDiffAt
  have db := diffAt_of_smooth ((m.change_smooth h.smooth_G).contDiffAt (x := axis t))
  have dc (u : V) : DifferentiableAt ℝ (fun q => u - u 0 • m.W q) p :=
    diffAt_of_smooth ((contDiff_const.sub (m.W_smooth.const_smul (u 0))).contDiffAt)
  ext a u v
  have he : (fun q => m.changeMetric g q u v) =
      (fun q => u 0 * v 0 + g q (u - u 0 • m.W q) (v - v 0 • m.W q) - g q u v) := rfl
  have da := (dg.clm_apply (dc u)).clm_apply (dc v)
  have da' : DifferentiableAt ℝ
      (fun q => u 0 * v 0 + g q (u - u 0 • m.W q) (v - v 0 • m.W q)) (axis t) :=
    (differentiableAt_const (u 0 * v 0)).add da
  have dv := (dg.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  change fderiv ℝ (m.changeMetric g) p a u v = 0
  rw [← deriv_bilin (f := m.changeMetric g) db, he,
    fderiv_fun_sub da' dv, fderiv_const_add, sub_apply,
    deriv_pair dg (dc u) (dc v), deriv_bilin dg]
  dsimp only [g, p]
  rw [m.erase_d, m.erase_d, h.G_axis, h.G_axis, h.dG, h.dG, m.W_axis]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e0, mul_one, sub_self,
    mul_zero, zero_add, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    neg_dotProduct, dotProduct_neg, dot_e, e_dot, m.time_zero, dotProduct_comm u (m.S t a)]
  ring

end MotionChart
end Lengths.Hyp
