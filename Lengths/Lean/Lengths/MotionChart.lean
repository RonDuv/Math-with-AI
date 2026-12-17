import Lengths.Motion

/-! Hyperbolic metric components on the middle line of a coordinate tube. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Real
namespace Lengths.Hyp
open Curv
open scoped Curv.Cached

def stretch (t : ℝ) (u : V) : V := vec (cosh t * u 0) (u 1) (u 2)

theorem stretch_metric (t : ℝ) (u v : V) :
    base (cyl t 0 0) (stretch t u) (stretch t v) = u ⬝ᵥ v := by
  rw [base_apply, ← lor_tan]
  have hf (w : V) : (tan (cyl t 0 0) (stretch t w)).1 = sinh t * w 0 := by
    rw [tan_fst, time_cyl, dot3]
    simp only [cyl_0, cyl_1, cyl_2, stretch, vec0, vec1, vec2, rad_zero, one_mul,
      zero_mul, add_zero]
    field_simp [(cosh_pos t).ne']
  rw [lor, hf, hf]
  simp only [tan_snd, stretch, dot3, vec0, vec1, vec2]
  linear_combination u 0 * v 0 * Real.cosh_sq_sub_sinh_sq t

/-- Exactly the axial information needed about an interpolating chart. -/
structure MotionChart (m : Motion) (φ : V → V) : Prop where
  smooth : ContDiff ℝ ∞ φ
  onAxis : ∀ t, φ (axis t) = cyl t 0 0
  dAxis : ∀ t a, fderiv ℝ φ (axis t) a = stretch t a
  ddAxis : ∀ t a b, fderiv ℝ (fderiv ℝ φ) (axis t) a b =
    (sinh t * (a ⬝ᵥ b) - cosh t * (m.S t a ⬝ᵥ b)) • e
  reflects : ∀ p, φ (flip p) = flip (φ p)

namespace MotionChart
variable {m : Motion} {φ : V → V} (h : MotionChart m φ)
include h

theorem G_axis (t : ℝ) (u v : V) : pullback base φ (axis t) u v = u ⬝ᵥ v := by
  rw [pullback_apply, h.dAxis, h.dAxis, h.onAxis, stretch_metric]

theorem invertible (t : ℝ) : (fderiv ℝ φ (axis t)).IsInvertible := by
  have hi : Function.Injective (fderiv ℝ φ (axis t)) := by
    intro u v hu
    rw [← sub_eq_zero, ← dotProduct_self_eq_zero, ← h.G_axis t, pullback_apply,
        map_sub, hu, sub_self, map_zero]
  exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ φ (axis t)).toLinearMap hi
    ).toContinuousLinearEquiv, rfl⟩

theorem smooth_G : ContDiff ℝ ∞ (pullback base φ) := smooth_pullback base_metric.smooth h.smooth

theorem G_invertible (t : ℝ) : (pullback base φ (axis t)).IsInvertible :=
  (positive_pullback (base_metric.pos _) (h.invertible t)).invertible

theorem G_connection (t : ℝ) (u v : V) :
    connection (pullback base φ) (axis t) u v = -(m.S t u ⬝ᵥ v) • e := by
  have hs : ContDiffAt ℝ 2 φ (axis t) := h.smooth.contDiffAt.of_le (by simp)
  have hm := h.G_axis t u v
  rw [pullback_apply] at hm
  apply (h.invertible t).injective
  rw [connection_pullback base_metric hs (h.invertible t), base_connection,
    hm, h.onAxis, axis_eq, h.ddAxis, map_smul, h.dAxis]
  apply vec_ext <;> simp [stretch]; ring

theorem dG (t : ℝ) (a u v : V) :
    fderiv ℝ (pullback base φ) (axis t) a u v =
      -(m.S t a ⬝ᵥ u) * v 0 + (-(m.S t a ⬝ᵥ v)) * u 0 := by
  rw [compatible (base_metric.symm.pullback φ)
      (diffAt_of_smooth h.smooth_G.contDiffAt) (h.G_invertible t),
      h.G_connection, h.G_connection, h.G_axis, h.G_axis,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_e, e_dot]

theorem G_num (t : ℝ) (u v : V) :
    numerator (jet (pullback base φ) (axis t)) u v = (u ⬝ᵥ v)^2 - (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  rw [← numerator_eq (base_metric.symm.pullback φ) h.smooth_G.contDiffAt (h.G_invertible t),
      pullback_apply, tensor_pullback base_metric h.smooth.contDiffAt
        (h.invertible t), base_curvature]
  change (pullback base φ (axis t) u v)^2 -
      (pullback base φ (axis t) u u) * (pullback base φ (axis t) v v) = _
  simp only [h.G_axis]

theorem G_flip (p u v : V) :
    pullback base φ (flip p) (flip u) (flip v) = pullback base φ p u v := by
  have he : φ ∘ flip = flip ∘ φ := funext h.reflects
  have hd (a : V) : fderiv ℝ φ (flip p) (flip a) = flip (fderiv ℝ φ p a) := by
    have hl := congrArg (fun f : V → V => fderiv ℝ f p a) he
    have hf := h.smooth.differentiable (by simp)
    change fderiv ℝ (φ ∘ flip) p a = fderiv ℝ (flip ∘ φ) p a at hl
    rw [fderiv_comp p (hf _) flip.differentiableAt,
      fderiv_comp p flip.differentiableAt (hf _), flip.fderiv, flip.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hl
    exact hl
  rw [pullback_apply, h.reflects, hd, hd, flip_base, pullback_apply]

end MotionChart
end Lengths.Hyp
