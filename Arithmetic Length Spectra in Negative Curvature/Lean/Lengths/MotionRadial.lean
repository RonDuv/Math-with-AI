import Lengths.MotionChart
import Lengths.CurvCoefficients
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Longitudinal second derivatives via the exact hyperbolic curvature. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Hyp
open Curv
open scoped Curv.Cached

theorem deriv_axis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → E} {t : ℝ} (h : DifferentiableAt ℝ g (axis t)) :
    deriv (fun s => g (axis s)) t = fderiv ℝ g (axis t) e :=
  (h.hasFDerivAt.comp_hasDerivAt t (axis_hasDeriv t)).deriv

theorem deriv_const_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E →L[ℝ] F} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (a : E) :
    deriv (fun s => f s a) t = deriv f t a := by
  simpa using (hf.hasDerivAt.clm_apply (hasDerivAt_const t a)).deriv

theorem deriv_dot_right {f : ℝ → V} {t : ℝ} (hf : DifferentiableAt ℝ f t) (v : V) :
    deriv (fun s => f s ⬝ᵥ v) t = deriv f t ⬝ᵥ v :=
  ((dotL.flip v).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

namespace MotionChart
variable {m : Motion} {φ : V → V} (h : MotionChart m φ)
include h

theorem ddG_axis (t : ℝ) (a u v : V) :
    fderiv ℝ (fderiv ℝ (pullback base φ)) (axis t) e a u v =
      -(deriv m.S t a ⬝ᵥ u) * v 0 + (-(deriv m.S t a ⬝ᵥ v)) * u 0 := by
  let G := pullback base φ
  let r := fun p => fderiv ℝ G p
  have dr : DifferentiableAt ℝ r (axis t) :=
    diffAt_of_smooth (smoothAt_deriv h.smooth_G.contDiffAt)
  have dr' : DifferentiableAt ℝ (fun p => r p a) (axis t) :=
    dr.clm_apply (differentiableAt_const a)
  have dr'' := (dr'.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v)
  have e1 : deriv (fun s => r (axis s) a u v) t = fderiv ℝ r (axis t) e a u v := by
    rw [deriv_axis dr'', deriv_bilin dr', deriv_fixed dr]
  have ds := (m.smooth.differentiable (by simp)) t
  have da : DifferentiableAt ℝ (fun s => m.S s a) t :=
    ds.clm_apply (differentiableAt_const a)
  have d (b : V) : DifferentiableAt ℝ (fun s => m.S s a ⬝ᵥ b) t :=
    (dotL.flip b).differentiableAt.comp t da
  have he : (fun s => r (axis s) a u v) =
      (fun s => -(m.S s a ⬝ᵥ u) * v 0 + -(m.S s a ⬝ᵥ v) * u 0) :=
    funext fun s => h.dG s a u v
  have dh (b : V) : HasDerivAt (fun s => m.S s a ⬝ᵥ b) (deriv m.S t a ⬝ᵥ b) t := by
    rw [← deriv_const_apply ds, ← deriv_dot_right da]
    exact (d b).hasDerivAt
  rw [← e1, he]
  exact (((dh u).neg.mul_const (v 0)).add ((dh v).neg.mul_const (u 0))).deriv

theorem radial (t : ℝ) {a : V} (ha : a 0 = 0) :
    fderiv ℝ (fderiv ℝ (pullback base φ)) (axis t) a a e e =
      2 * (a ⬝ᵥ a - deriv m.S t a ⬝ᵥ a) := by
  have hn := h.G_num t a e
  have hs := (h.smooth_G.contDiffAt (x := axis t)).isSymmSndFDerivAt (by simp)
  have hc (x y : V) :
      raise (jet (pullback base φ) (axis t)).1 (jet (pullback base φ) (axis t)).2.1 x y =
      -(m.S t x ⬝ᵥ y) • e := h.G_connection t x y
  have he : deriv m.S t e = 0 := by
    rw [← deriv_const_apply (m.smooth.differentiable (by simp) t), funext m.axial,
      deriv_const]
  simp only [numerator, firstPart, hc] at hn
  simp only [m.axial, zero_dotProduct, dot_e, m.time_zero,
    neg_zero, zero_smul, map_zero, zero_apply, secondPart, jet, hs a e, h.ddG_axis,
    he, e0, ha] at hn
  linarith

end MotionChart
end Lengths.Hyp
