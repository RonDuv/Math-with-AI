import Lengths.Hyper
import Lengths.CurvPullback

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv
open scoped Cached

/-! Verification of the exact hyperboloid jet at the origin. -/

private def factor (x : V) : ℝ := (1 + x ⬝ᵥ x)⁻¹

private theorem factor_smooth : ContDiff ℝ ∞ factor :=
  (contDiff_const.add (Hyp.smooth_dot contDiff_id contDiff_id)).inv
    (fun x => (Hyp.time_base_pos x).ne')

private def scaled (v x : V) : ℝ := Hyp.dotL.flip v x * factor x

private theorem scaled_smooth (v : V) : ContDiff ℝ ∞ (scaled v) :=
  (Hyp.dotL.flip v).contDiff.mul factor_smooth

private theorem scaled_zero (v : V) : scaled v 0 = 0 := by simp [scaled]

private theorem scaled_deriv_zero (v a : V) :
    fderiv ℝ (scaled v) 0 a = a ⬝ᵥ v := by
  have hf : factor 0 = 1 := by simp [factor]
  unfold scaled
  rw [fderiv_fun_mul (Hyp.dotL.flip v).differentiableAt
    (diffAt_of_smooth factor_smooth.contDiffAt)]
  simp only [map_zero, zero_smul, zero_add, hf, one_smul, ContinuousLinearMap.fderiv]
  rfl

private theorem metric_deriv {h : Field} (hd : ContDiff ℝ ∞ h)
    (he : ∀ x u v, h x u v = u ⬝ᵥ v - (x ⬝ᵥ u) * (x ⬝ᵥ v) / (1 + x ⬝ᵥ x))
    (b u v x : V) :
    fderiv ℝ h x b u v =
      0 - (Hyp.dotL.flip u x * fderiv ℝ (scaled v) x b + scaled v x * Hyp.dotL.flip u b) := by
  have eq : (fun q => h q u v) =
      (fun q => u ⬝ᵥ v - Hyp.dotL.flip u q * scaled v q) := by
    funext q
    rw [he, scaled, factor, div_eq_mul_inv, mul_assoc]
    rfl
  have hs := diffAt_of_smooth ((scaled_smooth v).contDiffAt (x := x))
  have hm : DifferentiableAt ℝ (fun q => Hyp.dotL.flip u q * scaled v q) x :=
    (Hyp.dotL.flip u).differentiableAt.mul hs
  rw [← deriv_bilin (diffAt_of_smooth hd.contDiffAt), eq,
    fderiv_fun_sub (differentiableAt_const (u ⬝ᵥ v)) hm,
    fderiv_fun_mul (Hyp.dotL.flip u).differentiableAt hs]
  simp only [fderiv_const_apply, ContinuousLinearMap.fderiv, sub_apply, add_apply,
    smul_apply, zero_apply, smul_eq_mul]

theorem standardJet_of_hyperbolic {h : Field} (hd : ContDiff ℝ ∞ h)
    (he : ∀ x u v, h x u v = u ⬝ᵥ v - (x ⬝ᵥ u) * (x ⬝ᵥ v) / (1 + x ⬝ᵥ x)) :
    StandardJet (jet h 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    change h 0 u v = _
    simp [he]
  · change fderiv ℝ h 0 = 0
    ext b u v
    rw [metric_deriv hd he]
    simp [scaled_zero]
  · intro a b u v
    change fderiv ℝ (fderiv ℝ h) 0 a b u v = _
    have dh := diffAt_of_smooth (smoothAt_deriv (hd.contDiffAt (x := 0)))
    have hs := diffAt_of_smooth ((scaled_smooth v).contDiffAt (x := 0))
    have hs' := diffAt_of_smooth (smoothAt_deriv ((scaled_smooth v).contDiffAt (x := 0)))
    have hdb : DifferentiableAt ℝ (fun q => fderiv ℝ (scaled v) q b) 0 :=
      hs'.clm_apply (differentiableAt_const b)
    have hl := (Hyp.dotL.flip u).differentiableAt (x := 0)
    have hc := differentiableAt_const (𝕜 := ℝ) (x := (0 : V)) (Hyp.dotL.flip u b)
    have h₁ : DifferentiableAt ℝ (fun q => Hyp.dotL.flip u q * fderiv ℝ (scaled v) q b) 0 :=
      hl.mul hdb
    have h₂ : DifferentiableAt ℝ (fun q => scaled v q * Hyp.dotL.flip u b) 0 := hs.mul hc
    have h₃ : DifferentiableAt ℝ (fun q =>
        Hyp.dotL.flip u q * fderiv ℝ (scaled v) q b + scaled v q * Hyp.dotL.flip u b) 0 :=
      h₁.add h₂
    rw [← deriv_fixed dh a b, ← deriv_bilin (dh.clm_apply (differentiableAt_const b)),
      funext (metric_deriv hd he b u v), fderiv_fun_sub (differentiableAt_const (0 : ℝ))
        h₃, fderiv_fun_add h₁ h₂,
      fderiv_fun_mul hl hdb, fderiv_fun_mul hs hc]
    simp only [fderiv_const_apply, ContinuousLinearMap.fderiv, map_zero, scaled_zero,
      zero_smul, zero_add, add_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul,
      scaled_deriv_zero, ContinuousLinearMap.flip_apply, Hyp.dotL_apply]
    ring

end Lengths.Curv

