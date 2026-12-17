import Lengths.MotionRadial
import Lengths.JetFacts

/-! The second derivative of the change in the metric. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Hyp
open Curv
open scoped Curv.Cached

def correction (m : Motion) (φ : V → V) : Field := m.changeMetric (pullback base φ)
def changeHess (m : Motion) (φ : V → V) (t : ℝ) : DDForm :=
  fderiv ℝ (fderiv ℝ (correction m φ)) (axis t)

theorem symm_correction (m : Motion) (φ : V → V) : Curv.Symmetric (correction m φ) :=
  m.change_symm (base_metric.symm.pullback φ)

namespace MotionChart

variable {m : Motion} {φ : V → V} (h : MotionChart m φ)
include h

theorem smooth_correction : ContDiff ℝ ∞ (correction m φ) :=
  m.change_smooth h.smooth_G

theorem hess_swap (t : ℝ) (a b : V) :
    changeHess m φ t a b = changeHess m φ t b a :=
  (h.smooth_correction.contDiffAt (x := axis t)).isSymmSndFDerivAt (by simp) a b

theorem hess_long (t : ℝ) :
    changeHess m φ t e = 0 := by
  have hd := diffAt_of_smooth (smoothAt_deriv (h.smooth_correction.contDiffAt (x := axis t)))
  change fderiv ℝ (fderiv ℝ (correction m φ)) (axis t) e = 0
  have he : (fun s => fderiv ℝ (correction m φ) (axis s)) = fun _ => 0 :=
    funext h.change_d_axis
  rw [← deriv_axis hd, he, deriv_const]

theorem hess_trans (t : ℝ) (a b : V) {u v : V} (hu : u 0 = 0) (hv : v 0 = 0) :
    changeHess m φ t a b u v = 0 := by
  have he : (fun x => correction m φ x u v) = fun _ => 0 := by
    funext x
    simp [correction, Motion.change_apply, hu, hv]
  unfold changeHess
  rw [← second_apply _ _ _ h.smooth_correction, he, second_zero]

theorem hess_flip (t : ℝ) {a b : V} (ha : a 0 = 0) (hb : b 0 = 0) (u v : V) :
    changeHess m φ t a b (flip u) (flip v) = changeHess m φ t a b u v := by
  have hh := second_field_equiv h.smooth_correction flip (m.change_flip h.G_flip)
    (axis t) a b u v
  rw [flip_axis, flip_transv ha, flip_transv hb] at hh
  simp only [map_neg, neg_apply, neg_neg] at hh
  exact hh

theorem hess_mixed (t : ℝ) {a b u : V}
    (ha : a 0 = 0) (hb : b 0 = 0) (hu : u 0 = 0) :
    changeHess m φ t a b e u = 0 ∧ changeHess m φ t a b u e = 0 := by
  have hl := h.hess_flip t ha hb e u
  have hr := h.hess_flip t ha hb u e
  rw [flip_e, flip_transv hu, map_neg] at hl
  rw [flip_e, flip_transv hu, map_neg, neg_apply] at hr
  constructor <;> linarith

theorem hess_time (t : ℝ) {a : V} (ha : a 0 = 0) :
    changeHess m φ t a a e e =
      2 * (deriv m.S t a ⬝ᵥ a + m.S t a ⬝ᵥ m.S t a - a ⬝ᵥ a) := by
  let g := pullback base φ
  let Y := fun p => e - m.W p
  have hy : ContDiff ℝ ∞ Y := contDiff_const.sub m.W_smooth
  have hz : Y (axis t) = 0 := by simp [Y]
  have hd : fderiv ℝ Y (axis t) a = -m.S t a := by
    unfold Y
    rw [fderiv_const_sub, neg_apply, m.W_diff]
  have he : (fun p => correction m φ p e e) =
      fun p => 1 + g p (Y p) (Y p) - g p e e := by
    funext p
    simp only [correction, Motion.change_apply, e0, one_mul, one_smul, g, Y]
  have hg : ContDiff ℝ ∞ g := h.smooth_G
  have hu : ContDiff ℝ ∞ (fun p => 1 + g p (Y p) (Y p)) :=
    contDiff_const.add ((hg.clm_apply hy).clm_apply hy)
  have hv : ContDiff ℝ ∞ (fun p => g p e e) :=
    (hg.clm_apply contDiff_const).clm_apply contDiff_const
  unfold changeHess
  rw [← second_apply _ _ _ h.smooth_correction, he, second_sub _ _ _ hu hv, second_add_left,
    second_square hg hy hz, second_apply _ _ _ hg, hd]
  simp only [map_neg, neg_apply, neg_neg]
  dsimp only [g]
  rw [h.G_axis, h.radial t ha]
  ring

theorem hess_time_all (t : ℝ) (a : V) :
    changeHess m φ t a a = changeHess m φ t (transv a) (transv a) := by
  have he : changeHess m φ t (transv a) = changeHess m φ t a := by
    ext b u v
    simp only [transv, map_sub, map_smul, h.hess_long, sub_apply, smul_apply, zero_apply,
      smul_eq_mul, mul_zero, sub_zero]
  rw [he, h.hess_swap t a (transv a), he]

theorem hess_formula (t : ℝ) {a b : V} (ha : a 0 = 0) (hb : b 0 = 0) (u v : V) :
    changeHess m φ t a b u v =
      (u 0 * v 0) * changeHess m φ t a b e e := by
  have hu : u = transv u + u 0 • e := (sub_add_cancel u _).symm
  have hv : v = transv v + v 0 • e := (sub_add_cancel v _).symm
  have hm := (h.hess_mixed t ha hb (transv0 u)).2
  have hm' := (h.hess_mixed t ha hb (transv0 v)).1
  have hz := h.hess_trans t a b (transv0 u) (transv0 v)
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, hm, hm', hz, smul_eq_mul]
  ring

end MotionChart
end Lengths.Hyp
