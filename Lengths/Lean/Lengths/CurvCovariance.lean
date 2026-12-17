import Mathlib.Tactic.Abel
import Lengths.CurvTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv
open scoped Cached

/-! Covariance of the curvature tensor used by the coordinate question. -/

/-- Bundled directional derivatives, in the same order as `Lengths.curvature`. -/
def tensor (g : Field) (p u v w : V) : V :=
  fderiv ℝ (connection g) p u v w - fderiv ℝ (connection g) p v u w +
    connection g p u (connection g p v w) - connection g p v (connection g p u w)

theorem curvature_eq_tensor {g : Field} (hg : SmoothMetric g) {X : Type}
    (P : Patch 3 X) (hP : P.conn = symbols g) (p u v w : V) :
    curvature P p u v w = tensor g p u v w := by
  have hc := diffAt_of_smooth (hg.connection_smooth.contDiffAt (x := p))
  unfold curvature tensor
  rw [hP]
  simp only [symbols, deriv_bilin hc]

/-- Differentiate the transformation formula. Invertibility at the point
suffices, since it is open in the space of derivatives. -/
theorem deriv_connection_pullback {g : Field} (hg : SmoothMetric g) {f : V → V} {p : V}
    (hf : ContDiffAt ℝ ∞ f p) (hi : (fderiv ℝ f p).IsInvertible) (u v w : V) :
    fderiv ℝ f p (fderiv ℝ (connection (pullback g f)) p u v w) +
      fderiv ℝ (fderiv ℝ f) p u (connection (pullback g f) p v w) =
    fderiv ℝ (connection g) (f p) (fderiv ℝ f p u) (fderiv ℝ f p v) (fderiv ℝ f p w) +
      connection g (f p) (fderiv ℝ (fderiv ℝ f) p u v) (fderiv ℝ f p w) +
      connection g (f p) (fderiv ℝ f p v) (fderiv ℝ (fderiv ℝ f) p u w) +
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p u v w := by
  have hf₂ : ContDiffAt ℝ 2 f p := hf.of_le (by simp)
  have hd := smoothAt_deriv hf
  have ie : ∀ᶠ q in 𝓝 p, (fderiv ℝ f q).IsInvertible :=
    hd.continuousAt.eventually hi.eventually_nhds
  have he :
      (fun q => fderiv ℝ f q (connection (pullback g f) q v w)) =ᶠ[𝓝 p]
        (fun q => connection g (f q) (fderiv ℝ f q v) (fderiv ℝ f q w) +
          fderiv ℝ (fderiv ℝ f) q v w) := by
    filter_upwards [ie, hf₂.eventually (by simp)] with q hq hq₂
    exact connection_pullback hg hq₂ hq v w
  have dc := diffAt_of_smooth (smoothAt_connection (smoothAt_pullback hg.smooth.contDiffAt hf)
    (positive_pullback (hg.pos (f p)) hi).invertible)
  have df := diffAt_of_smooth hf
  have dd := diffAt_of_smooth hd
  have dd₂ := diffAt_of_smooth (smoothAt_deriv hd)
  have dcg := diffAt_of_smooth (hg.connection_smooth.contDiffAt (x := f p))
  have dc' : DifferentiableAt ℝ (fun q => connection (pullback g f) q v w) p :=
    (dc.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)
  have da : DifferentiableAt ℝ
      (fun q => connection g (f q) (fderiv ℝ f q v) (fderiv ℝ f q w)) p :=
    ((dcg.comp p df).clm_apply (dd.clm_apply (differentiableAt_const v))).clm_apply
      (dd.clm_apply (differentiableAt_const w))
  have db : DifferentiableAt ℝ (fun q => fderiv ℝ (fderiv ℝ f) q v w) p :=
    (dd₂.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)
  have e := congrArg (fun a : V →L[ℝ] V => a u) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_clm_apply dd dc', fderiv_fun_add da db] at e
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    deriv_bilin dc, deriv_bilin dd₂, deriv_transformed dcg df dd] at e
  exact e


theorem tensor_pullback {g : Field} (hg : SmoothMetric g) {f : V → V} {p : V}
    (hf : ContDiffAt ℝ ∞ f p) (hi : (fderiv ℝ f p).IsInvertible) (u v w : V) :
    fderiv ℝ f p (tensor (pullback g f) p u v w) =
      tensor g (f p) (fderiv ℝ f p u) (fderiv ℝ f p v) (fderiv ℝ f p w) := by
  have hf₂ : ContDiffAt ℝ 2 f p := hf.of_le (by simp)
  have h₂ := hf.isSymmSndFDerivAt (by simp)
  have h₃ := (smoothAt_deriv hf).isSymmSndFDerivAt (by simp)
  have du := eq_sub_of_add_eq (deriv_connection_pullback hg hf hi u v w)
  have dv := eq_sub_of_add_eq (deriv_connection_pullback hg hf hi v u w)
  simp only [tensor, map_sub, map_add, du, dv, connection_pullback hg hf₂ hi, h₂ v u, h₃ v u]
  abel

end Lengths.Curv
