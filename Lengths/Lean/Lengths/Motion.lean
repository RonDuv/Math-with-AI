import Lengths.CylinderPara
import Lengths.HyperCurvature

/-!
# A family of unit curves in a saddle-shaped coordinate chart

The coordinate t is longitudinal. A profile is a symmetric infinitesimal
motion of the two transverse coordinates. Zero time component is expressed
by killing the longitudinal axis and symmetry.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Real
namespace Lengths.Hyp
open Curv
open scoped Curv.Cached

def e : V := vec 1 0 0
def axis (t : ℝ) : V := vec t 0 0
def dt : V →L[ℝ] ℝ := ContinuousLinearMap.proj 0
def transv (a : V) := a - (a 0) • e

@[simp] theorem e0 : e 0 = 1 := rfl
@[simp] theorem e1 : e 1 = 0 := rfl
@[simp] theorem e2 : e 2 = 0 := rfl
@[simp] theorem axis0 (t : ℝ) : axis t 0 = t := rfl
@[simp] theorem axis1 (t : ℝ) : axis t 1 = 0 := rfl
@[simp] theorem axis2 (t : ℝ) : axis t 2 = 0 := rfl
@[simp] theorem dt_apply (p : V) : dt p = p 0 := rfl
@[simp] theorem dot_e (a : V) : a ⬝ᵥ e = a 0 := by simp [dot3]
@[simp] theorem e_dot (a : V) : e ⬝ᵥ a = a 0 := by simp [dot3]
@[simp] theorem transv0 (v : V) : transv v 0 = 0 := by simp [transv]
@[simp] theorem transv1 (v : V) : transv v 1 = v 1 := by simp [transv]
@[simp] theorem transv2 (v : V) : transv v 2 = v 2 := by simp [transv]

theorem axis_smul (t : ℝ) : axis t = t • e := by
  apply vec_ext <;> simp

theorem axis_hasDeriv (t : ℝ) : HasDerivAt axis e t := by
  have h := (hasDerivAt_id' t).smul_const e
  simpa only [← axis_smul, one_smul] using h

theorem axis_eq (t : ℝ) : cyl t 0 0 = sinh t • e := by
  simp [cyl, ← axis_smul, axis]

theorem norm_transv (u : V) : ‖transv u‖ ≤ ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  fin_cases i
  · simp
  · simpa using norm_le_pi_norm u (1 : Fin 3)
  · simpa using norm_le_pi_norm u (2 : Fin 3)

abbrev Endo := V →L[ℝ] V

structure Motion where
  S : ℝ → Endo
  smooth : ContDiff ℝ ∞ S
  axial : ∀ t, S t e = 0
  symm : ∀ t a b, S t a ⬝ᵥ b = a ⬝ᵥ S t b

namespace Motion
variable (m : Motion)

theorem axial_axis (s t : ℝ) : m.S s (axis t) = 0 := by
  rw [axis_smul, map_smul, m.axial, smul_zero]

@[simp] theorem time_zero (s : ℝ) (a : V) : m.S s a 0 = 0 := by
  rw [← dot_e (m.S s a), m.symm, m.axial, dotProduct_zero]

/-- The prescribed generator of the transverse flow at (t,x,y). -/
def W (p : V) : V := e + m.S (p 0) p

@[simp] theorem W_axis (t : ℝ) : m.W (axis t) = e := by
  simp [W, axial_axis]

@[simp] theorem W_time (p : V) : m.W p 0 = 1 := by simp [W]

theorem S_smooth : ContDiff ℝ ∞ (fun x : V => m.S (x 0)) :=
  m.smooth.comp dt.contDiff

@[fun_prop] theorem W_smooth : ContDiff ℝ ∞ m.W :=
  contDiff_const.add (m.S_smooth.clm_apply contDiff_id)

theorem W_diff (t : ℝ) (a : V) :
    fderiv ℝ m.W (axis t) a = m.S t a := by
  let r := fun x : V => m.S (x 0)
  have dr : DifferentiableAt ℝ r (axis t) := diffAt_of_smooth (m.S_smooth.contDiffAt (x := axis t))
  have hi := differentiableAt_id (𝕜 := ℝ) (x := axis t)
  have he : (fun x : V => r x (axis t)) = (fun _ => (0 : V)) :=
    funext fun x => m.axial_axis (x 0) t
  have hz : fderiv ℝ r (axis t) a (axis t) = 0 := by
    rw [← deriv_fixed (f := r) dr, he, fderiv_const_apply, zero_apply]
  change fderiv ℝ (fun q => e + r q (id q)) (axis t) a = _
  rw [fderiv_fun_add (differentiableAt_const _) (dr.clm_apply hi),
      fderiv_clm_apply dr hi, fderiv_const_apply, zero_add, fderiv_id,
      add_apply, ContinuousLinearMap.flip_apply, id_eq, hz, add_zero]
  rfl

/-- Quantitative Riccati error on the transverse plane, in the product norm. -/
def Slow (δ : ℝ) : Prop :=
  ∀ t a, a 0 = 0 →
   |(deriv m.S t a) ⬝ᵥ a + m.S t a ⬝ᵥ m.S t a - a ⬝ᵥ a| ≤ δ * ‖a‖^2

end Motion

/-- Reflection about the longitudinal axis. -/
def flip : Endo := LinearMap.toContinuousLinearMap
  {toFun := fun v => vec (v 0) (-v 1) (-v 2)
   map_add' := by intro u v; refine vec_ext rfl ?_ ?_ <;> simp [add_comm]
   map_smul' := by intro r u; refine vec_ext rfl ?_ ?_ <;> simp}

theorem flip_apply (u : V) : flip u = vec (u 0) (-u 1) (-u 2) := rfl
@[simp] theorem flip_axis (t : ℝ) : flip (axis t) = axis t := by simp [flip_apply, axis]
@[simp] theorem flip_e : flip e = e := flip_axis 1

theorem flip_transv {a : V} (ha : a 0 = 0) : flip a = -a := by
  exact vec_ext (by simp [flip_apply, ha]) rfl rfl

theorem flip_dot (x y : V) : flip x ⬝ᵥ flip y = x ⬝ᵥ y := by
  simp [dot3, flip_apply]

theorem flip_base (p u v : V) : base (flip p) (flip u) (flip v) = base p u v := by
  simp only [base_apply, gH, flip_dot]

theorem Motion.flip_W (m : Motion) (p : V) : m.W (flip p) = flip (m.W p) := by
  have he : flip p = (2*p 0) • e - p := by
    apply vec_ext <;> simp [flip_apply]; ring
  unfold Motion.W
  rw [map_add, flip_e, flip_transv (m.time_zero _ _)]
  congr 1
  change m.S (p 0) (flip p) = _
  rw [he, map_sub, map_smul, m.axial, smul_zero, zero_sub]

end Lengths.Hyp
