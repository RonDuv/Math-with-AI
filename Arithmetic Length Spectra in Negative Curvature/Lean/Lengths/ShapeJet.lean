import Lengths.JetFacts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A scalar coordinate with a prescribed quadratic part along the axis. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Real
namespace Lengths.Hyp
open Curv
open scoped Curv.Cached

def coor (i : Fin 3) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
@[simp] theorem coor_apply (i : Fin 3) (p : V) : coor i p = p i := rfl

theorem dcoor {φ : V → V} (hφ : ContDiff ℝ ∞ φ) (p a : V) (i : Fin 3) :
    fderiv ℝ (fun q => φ q i) p a = fderiv ℝ φ p a i := by
  change fderiv ℝ (coor i ∘ φ) p a = _
  rw [fderiv_comp p (coor i).differentiableAt (diffAt_of_smooth hφ.contDiffAt),
    (coor i).fderiv, ContinuousLinearMap.comp_apply]
  rfl

theorem ddcoor {φ : V → V} (hφ : ContDiff ℝ ∞ φ) (p a b : V) (i : Fin 3) :
    second (fun q => φ q i) p a b = fderiv ℝ (fderiv ℝ φ) p a b i := by
  have hd : ContDiff ℝ ∞ (fun q => fderiv ℝ φ q b) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  unfold second
  simp only [dcoor hφ, dcoor hd, deriv_fixed
    (diffAt_of_smooth (smoothAt_deriv (hφ.contDiffAt (x := p))))]

theorem second_add {f g : V → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p a b : V) :
    second (fun x => f x + g x) p a b = second f p a b + second g p a b := by
  have he : (fun x => fderiv ℝ (fun y => f y + g y) x b) =
      fun x => fderiv ℝ f x b + fderiv ℝ g x b := by
    funext x
    rw [fderiv_fun_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _), add_apply]
  unfold second
  rw [he, fderiv_fun_add
    ((diffAt_of_smooth (smoothAt_deriv hf.contDiffAt)).clm_apply (differentiableAt_const b))
    ((diffAt_of_smooth (smoothAt_deriv hg.contDiffAt)).clm_apply (differentiableAt_const b)),
    add_apply]

def quad (g : Field) (p : V) : ℝ := g p (erase e p) (erase e p)

theorem smooth_quad {g : Field} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (quad g) :=
  (hg.clm_apply (erase e).contDiff).clm_apply (erase e).contDiff

@[simp] theorem erase_axis (s : ℝ) : erase e (axis s) = 0 := by
  rw [erase_apply, axis0, axis_smul, sub_self]

@[simp] theorem quad_axis (g : Field) (s : ℝ) : quad g (axis s) = 0 := by
  simp [quad]

def coordPlus (f : V → ℝ) (g : Field) (p : V) : ℝ := f p + quad g p

theorem d_coordPlus {f : V → ℝ} {g : Field} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (s : ℝ) (a : V) :
    fderiv ℝ (coordPlus f g) (axis s) a = fderiv ℝ f (axis s) a := by
  unfold coordPlus
  rw [fderiv_fun_add (diffAt_of_smooth hf.contDiffAt)
    (diffAt_of_smooth (smooth_quad hg).contDiffAt), add_apply]
  unfold quad
  rw [deriv_pair (diffAt_of_smooth hg.contDiffAt) (erase e).differentiableAt
    (erase e).differentiableAt]
  simp

theorem dd_coordPlus {f : V → ℝ} {g : Field} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (s : ℝ) (a b : V) :
    second (coordPlus f g) (axis s) a b =
      second f (axis s) a b + (g (axis s) (transv b) (transv a) +
        g (axis s) (transv a) (transv b)) := by
  unfold coordPlus
  rw [second_add hf (smooth_quad hg)]
  unfold quad
  rw [second_square hg (erase e).contDiff (erase_axis s), (erase e).fderiv, erase_e, erase_e]

def along (p : V) : ℝ := sinh (dt p)
theorem smooth_along : ContDiff ℝ ∞ along := dt.contDiff.sinh

theorem d_along (p a : V) : fderiv ℝ along p a = cosh (p 0) * a 0 := by
  unfold along
  rw [(dt.hasFDerivAt (x := p)).sinh.fderiv, smul_apply, smul_eq_mul, dt_apply, dt_apply]

theorem dd_along (p a b : V) : second along p a b = sinh (p 0) * a 0 * b 0 := by
  have he : (fun q => fderiv ℝ along q b) = fun q => cosh (dt q) * b 0 :=
    funext fun q => d_along q b
  unfold second
  rw [he, fderiv_mul_const (dt.differentiableAt.cosh),
    (dt.hasFDerivAt (x := p)).cosh.fderiv, smul_apply, smul_apply]
  simp only [dt_apply, smul_eq_mul]
  ring

theorem dd_proj (i : Fin 3) (p a b : V) : second (coor i) p a b = 0 := by
  simp only [second, (coor i).fderiv, fderiv_const_apply, zero_apply]

end Lengths.Hyp
