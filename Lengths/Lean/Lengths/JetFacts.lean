import Lengths.MotionChange
import Lengths.CurvCoefficients
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Second derivatives of bilinear contractions and parity under a linear symmetry. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Hyp
open Curv
open scoped Curv.Cached

section Scalar
variable (p u v : V)

def second (f : V → ℝ) (p u v : V) : ℝ :=
  fderiv ℝ (fun x => fderiv ℝ f x v) p u

theorem second_apply {g : Field} (hg : ContDiff ℝ ∞ g) (a b : V) :
    second (fun x => g x a b) p u v = fderiv ℝ (fderiv ℝ g) p u v a b :=
  (jet_second_apply hg.contDiffAt u v a b).symm

theorem second_zero (k : ℝ) : second (fun _ => k) p u v = 0 := by
  simp only [second, fderiv_const_apply, zero_apply]

theorem second_sub {f g : V → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    second (fun x => f x - g x) p u v = second f p u v - second g p u v := by
  have he : (fun x => fderiv ℝ (fun y => f y - g y) x v) =
      fun x => fderiv ℝ f x v - fderiv ℝ g x v := by
    funext x
    rw [fderiv_fun_sub (hf.differentiable (by simp) _) (hg.differentiable (by simp) _), sub_apply]
  unfold second
  rw [he, fderiv_fun_sub
    ((diffAt_of_smooth (smoothAt_deriv hf.contDiffAt)).clm_apply (differentiableAt_const v))
    ((diffAt_of_smooth (smoothAt_deriv hg.contDiffAt)).clm_apply (differentiableAt_const v)),
    sub_apply]

theorem second_add_left (f : V → ℝ) (k : ℝ) :
    second (fun x => k + f x) p u v = second f p u v := by
  simp only [second, fderiv_const_add]

theorem second_comp {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (l : Endo) :
    second (f ∘ l) p u v = second f (l p) (l u) (l v) := by
  have he : (fun x => fderiv ℝ (f ∘ l) x v) = (fun x => fderiv ℝ f x (l v)) ∘ l := by
    funext x
    rw [fderiv_comp x (hf.differentiable (by simp) _) l.differentiableAt,
        ContinuousLinearMap.comp_apply, l.fderiv]
    rfl
  have hd : DifferentiableAt ℝ (fun x => fderiv ℝ f x (l v)) (l p) :=
    (diffAt_of_smooth (smoothAt_deriv hf.contDiffAt)).clm_apply (differentiableAt_const _)
  unfold second
  rw [he, fderiv_comp p hd l.differentiableAt, ContinuousLinearMap.comp_apply, l.fderiv]

end Scalar

theorem second_field_equiv {g : Field} (hg : ContDiff ℝ ∞ g) (l : Endo)
    (he : ∀ p a b, g (l p) (l a) (l b) = g p a b) (p u v a b : V) :
    fderiv ℝ (fderiv ℝ g) (l p) (l u) (l v) (l a) (l b) = fderiv ℝ (fderiv ℝ g) p u v a b := by
  have eq : (fun q => g q (l a) (l b)) ∘ l = fun x => g x a b :=
    funext fun x => he x a b
  rw [← second_apply _ _ _ hg, ← second_comp _ _ _
    ((hg.clm_apply contDiff_const).clm_apply contDiff_const) l, eq, second_apply _ _ _ hg]

theorem second_square {g : Field} {Y : V → V} (hg : ContDiff ℝ ∞ g)
    (hy : ContDiff ℝ ∞ Y) {p : V} (h0 : Y p = 0) (u v : V) :
    second (fun q => g q (Y q) (Y q)) p u v =
      g p (fderiv ℝ Y p v) (fderiv ℝ Y p u) + g p (fderiv ℝ Y p u) (fderiv ℝ Y p v) := by
  have dg := hg.differentiable (by simp)
  have dy := hy.differentiable (by simp)
  let h : Field := fun q => fderiv ℝ g q v
  let Z := fun q => fderiv ℝ Y q v
  have dh : DifferentiableAt ℝ h p :=
    (diffAt_of_smooth (smoothAt_deriv hg.contDiffAt)).clm_apply (differentiableAt_const v)
  have dz : DifferentiableAt ℝ Z p :=
    (diffAt_of_smooth (smoothAt_deriv hy.contDiffAt)).clm_apply (differentiableAt_const v)
  have he : (fun q => fderiv ℝ (fun x => g x (Y x) (Y x)) q v) =
      fun q => h q (Y q) (Y q) + g q (Z q) (Y q) + g q (Y q) (Z q) :=
    funext fun q => deriv_pair (dg q) (dy q) (dy q) v
  have da := (dh.clm_apply (dy p)).clm_apply (dy p)
  have db := ((dg p).clm_apply dz).clm_apply (dy p)
  have dc := ((dg p).clm_apply (dy p)).clm_apply dz
  have dab : DifferentiableAt ℝ (fun q => h q (Y q) (Y q) + g q (Z q) (Y q)) p :=
    da.add db
  unfold second
  rw [he, fderiv_fun_add dab dc, fderiv_fun_add da db, add_apply, add_apply,
    deriv_pair dh (dy p) (dy p), deriv_pair (dg p) dz (dy p), deriv_pair (dg p) (dy p) dz]
  simp only [h0, map_zero, zero_apply, zero_add, add_zero]
  rfl

end Lengths.Hyp
