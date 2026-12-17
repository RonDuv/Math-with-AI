import Lengths.ShapeJet
import Lengths.MotionEstimate

/-! The two interpolations are instances of the same smooth coordinate formula. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Real
namespace Lengths.Hyp
open Curv
open scoped Curv.Cached

structure Profile where
  m : Motion
  p : ℝ → ℝ
  q : ℝ → ℝ
  sp : ContDiff ℝ ∞ p
  sq : ContDiff ℝ ∞ q

namespace Profile
variable (r : Profile)

def k (s : ℝ) := (exp s * r.p s - exp (-s) * (1 - r.p s)) / 2

def zQuad (u : V) : Form :=
  ((sinh (u 0) / 2) • dotL - (cosh (u 0) / 2) • dotL.comp (r.m.S (u 0))) +
    (r.k (u 0) * u 2 ^ 2) • (coor 1).smulRight (coor 1)
def xQuad (u : V) : Form := (r.q (u 0) * u 1) • (coor 2).smulRight (coor 2)
def yQuad (u : V) : Form := ((1 - r.q (u 0)) * u 2) • (coor 1).smulRight (coor 1)

def chart (u : V) : V :=
  vec (coordPlus along r.zQuad u)
      (coordPlus (coor 1) r.xQuad u)
      (coordPlus (coor 2) r.yQuad u)

theorem zQuad_apply (u a b : V) :
    r.zQuad u a b = sinh (u 0) / 2 * (a ⬝ᵥ b) -
      cosh (u 0) / 2 * ((r.m.S (u 0) a) ⬝ᵥ b) +
      r.k (u 0) * u 2 ^ 2 * (a 1 * b 1) := rfl
theorem xQuad_apply (u a b : V) :
    r.xQuad u a b = r.q (u 0) * u 1 * (a 2 * b 2) := rfl
theorem yQuad_apply (u a b : V) :
    r.yQuad u a b = (1 - r.q (u 0)) * u 2 * (a 1 * b 1) := rfl

theorem k_smooth : ContDiff ℝ ∞ r.k := by
  have hp := r.sp
  unfold k
  fun_prop

theorem z_smooth : ContDiff ℝ ∞ r.zQuad := by
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
  simp only [zQuad_apply]
  have hs := r.m.smooth
  have hk := r.k_smooth
  fun_prop

theorem x_smooth : ContDiff ℝ ∞ r.xQuad := by
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
  simp only [xQuad_apply]
  have hq := r.sq
  fun_prop

theorem y_smooth : ContDiff ℝ ∞ r.yQuad := by
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
  simp only [yQuad_apply]
  have hq := r.sq
  fun_prop

theorem chart_smooth : ContDiff ℝ ∞ r.chart :=
  smooth_vec (smooth_along.add (smooth_quad r.z_smooth))
    ((coor 1).contDiff.add (smooth_quad r.x_smooth))
    ((coor 2).contDiff.add (smooth_quad r.y_smooth))

theorem chart_axis (s : ℝ) : r.chart (axis s) = cyl s 0 0 := by
  simp [chart, coordPlus, along, cyl]

theorem d_axis (s : ℝ) (a : V) : fderiv ℝ r.chart (axis s) a = stretch s a := by
  apply vec_ext
  · rw [← dcoor r.chart_smooth]
    change fderiv ℝ (coordPlus along r.zQuad) (axis s) a = _
    rw [d_coordPlus smooth_along r.z_smooth, d_along]
    rfl
  · rw [← dcoor r.chart_smooth]
    change fderiv ℝ (coordPlus (coor 1) r.xQuad) (axis s) a = _
    rw [d_coordPlus (coor 1).contDiff r.x_smooth, (coor 1).fderiv]
    rfl
  · rw [← dcoor r.chart_smooth]
    change fderiv ℝ (coordPlus (coor 2) r.yQuad) (axis s) a = _
    rw [d_coordPlus (coor 2).contDiff r.y_smooth, (coor 2).fderiv]
    rfl

theorem s_trans (t : ℝ) (a b : V) :
    r.m.S t (transv a) ⬝ᵥ transv b = r.m.S t a ⬝ᵥ b := by
  simp [transv, r.m.axial, dotProduct_sub, dotProduct_smul]

theorem dd_axis (s : ℝ) (a b : V) :
    fderiv ℝ (fderiv ℝ r.chart) (axis s) a b =
      (sinh s * (a ⬝ᵥ b) - cosh s * (r.m.S s a ⬝ᵥ b)) • e := by
  apply vec_ext
  · rw [← ddcoor r.chart_smooth]
    change second (coordPlus along r.zQuad) (axis s) a b = _
    rw [dd_coordPlus smooth_along r.z_smooth, dd_along, zQuad_apply, zQuad_apply, axis0,
        r.s_trans, r.s_trans, r.m.symm s b a, dotProduct_comm b (r.m.S s a)]
    simp only [dot3, axis2, transv0, transv1, transv2, Pi.smul_apply, smul_eq_mul, e0]
    ring
  · rw [← ddcoor r.chart_smooth]
    change second (coordPlus (coor 1) r.xQuad) (axis s) a b = _
    rw [dd_coordPlus (coor 1).contDiff r.x_smooth, dd_proj]
    simp [xQuad_apply]
  · rw [← ddcoor r.chart_smooth]
    change second (coordPlus (coor 2) r.yQuad) (axis s) a b = _
    rw [dd_coordPlus (coor 2).contDiff r.y_smooth, dd_proj]
    simp [yQuad_apply]

theorem formula (u : V) : r.chart u =
    vec (sinh (u 0) + (sinh (u 0) * (u 1 ^ 2 + u 2 ^ 2) -
      cosh (u 0) * (r.m.S (u 0) u ⬝ᵥ u)) / 2 + r.k (u 0) * u 1 ^ 2 * u 2 ^ 2)
      (u 1 + r.q (u 0) * u 1 * u 2 ^ 2)
      (u 2 + (1 - r.q (u 0)) * u 2 * u 1 ^ 2) := by
  have h : transv u ⬝ᵥ transv u = u 1 ^ 2 + u 2 ^ 2 := by simp [dot3, pow_two]
  simp only [chart, coordPlus, quad, erase_e, zQuad_apply, xQuad_apply, yQuad_apply, r.s_trans,
    h, coor_apply, along, dt_apply, transv1, transv2]
  congr 1 <;> ring

theorem reflects (u : V) : r.chart (flip u) = flip (r.chart u) := by
  have ht : flip u 0 = u 0 := rfl
  have hh : r.m.S (u 0) (flip u) ⬝ᵥ flip u = r.m.S (u 0) u ⬝ᵥ u := by
    have he : flip u = (2*u 0) • e - u := by
      apply vec_ext <;> simp [flip_apply]; ring
    simp [he, map_sub, r.m.axial, dotProduct_sub, dotProduct_smul]
  rw [formula, formula, ht, hh]
  apply vec_ext <;> simp only [flip_apply, vec0, vec1, vec2] <;> ring

theorem isChart : MotionChart r.m r.chart :=
  ⟨r.chart_smooth, r.chart_axis, r.d_axis, r.dd_axis, r.reflects⟩

end Profile
end Lengths.Hyp
