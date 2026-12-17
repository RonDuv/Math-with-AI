import Lengths.CalibEnergy
import Lengths.Boost

/-!
# Hyperbolic lines in a centered hyperplane

Each radial line admits translations by Lorentz frames fixing the
normal. Thus its dual energy may be differentiated anew at every point
in centered coordinates without derivatives of the change of frame.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
namespace Lengths.Calib
open Hyp
open Curv (Cov Form SmoothMetric jet pullback diffAt_of_smooth)
open scoped Curv.Cached
open Real (sinh cosh)

def ray (w : V) (s : ℝ) : V := sinh s • w

@[simp] theorem ray_zero (w : V) : ray w 0 = 0 := by simp [ray]

theorem ray_smooth (w : V) : ContDiff ℝ ∞ (ray w) :=
  Real.contDiff_sinh.smul contDiff_const

theorem ray_deriv (w : V) : deriv (ray w) = fun s => cosh s • w :=
  funext fun s => ((Real.hasDerivAt_sinh s).smul_const w).deriv

@[simp] theorem ray_vel (w : V) : deriv (ray w) 0 = w := by simp [ray_deriv]

@[simp] theorem ray_accel (w : V) : deriv (deriv (ray w)) 0 = 0 := by
  rw [ray_deriv, ((Real.hasDerivAt_cosh 0).smul_const w).deriv]
  simp

variable {w n : V}

theorem ray_time (hw : w ⬝ᵥ w = 1) (s : ℝ) : time (ray w s) = cosh s := by
  have hs := time_sq (ray w s)
  simp only [ray, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw] at hs
  unfold ray
  nlinarith only [hs, time_pos (sinh s • w), Real.cosh_pos s, Real.cosh_sq_sub_sinh_sq s]

theorem exists_ray {x : V} (hx : x ≠ 0) (hn : x ⬝ᵥ n = 0) :
    ∃ w s, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ n = 0 ∧ 0 ≤ s ∧ ray w s = x := by
  let r := Real.sqrt (x ⬝ᵥ x)
  have hr : 0 < r := Real.sqrt_pos.mpr (dot_pos hx)
  have hr2 : r^2 = x ⬝ᵥ x := Real.sq_sqrt (dot_nn _)
  have ht : 1 ≤ r + time x := by linarith only [hr, one_le_time x]
  have hp : 0 < r + time x := zero_lt_one.trans_le ht
  have hs : sinh (Real.log (r + time x)) = r := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hp]
    field_simp
    nlinarith only [hr2, time_sq x]
  refine ⟨r⁻¹ • x, Real.log (r + time x), ?_, ?_, Real.log_nonneg ht, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr2]
    field_simp
  · simp [smul_dotProduct, hn]
  · rw [ray, hs, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

def axialMap (w : V) (s : ℝ) (z : A) : A :=
  (cosh s * z.1 + sinh s * (w ⬝ᵥ z.2),
    z.2 + ((cosh s - 1) * (w ⬝ᵥ z.2) + sinh s * z.1) • w)

def axial (hw : w ⬝ᵥ w = 1) (s : ℝ) : Frame := Frame.mkMap (axialMap w s)
  (by
    intro u v
    refine Prod.ext ?_ (funext fun i => ?_) <;>
      simp only [axialMap, Prod.fst_add, Prod.snd_add, dotProduct_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring)
  (by
    intro r u
    refine Prod.ext ?_ (funext fun i => ?_) <;>
      simp only [axialMap, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring)
  (by
    intro u v
    simp only [lor, axialMap, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hw]
    rw [dotProduct_comm u.2 w]
    linear_combination ((w ⬝ᵥ u.2) * (w ⬝ᵥ v.2) - u.1 * v.1) *
      Real.cosh_sq_sub_sinh_sq s)
  (by simpa [axialMap] using Real.cosh_pos s)

theorem axial_L (hw : w ⬝ᵥ w = 1) (s : ℝ) (z : A) :
    (axial hw s).L z = axialMap w s z := rfl

theorem axial_shift (hw : w ⬝ᵥ w = 1) (s u : ℝ) :
    (axial hw s).act (ray w u) = ray w (s + u) := by
  rw [Frame.act, axial_L, axialMap, pt_snd, pt_fst, ray_time hw]
  simp only [ray, dotProduct_smul, smul_eq_mul, hw, ← add_smul, Real.sinh_add]
  congr 1
  ring

theorem axial_fix (hw : w ⬝ᵥ w = 1) (hn : w ⬝ᵥ n = 0) (s : ℝ) :
    (axial hw s).L (0,n) = (0,n) := by
  simp [axial_L, axialMap, hn]

theorem lor_spatial (x v n : V) : lor (tan x v) (0,n) = dotL n v := by
  simp [lor, dotL_apply, dotProduct_comm v n]

theorem frame_invariant_covector (f : Frame) (hf : f.L (0,n) = (0,n)) (x v : V) :
    dotL n (fderiv ℝ f.act x v) = dotL n v := by
  rw [← lor_spatial (f.act x), ← lor_spatial x, f.tan_act]
  calc
    lor (f.L (tan x v)) (0,n) = lor (f.L (tan x v)) (f.L (0,n)) := by rw [hf]
    _ = _ := f.iso _ _

variable {g : Curv.Field}

theorem energy_invariant (hg : SmoothMetric g) (f : Frame) (x : V) (a : Cov)
    (ha : ∀ v, a (fderiv ℝ f.act x v) = a v) :
    a ((pullback g f.act x).inverse a) = a ((g (f.act x)).inverse a) := by
  let q := (pullback g f.act x).inverse a
  have hq : pullback g f.act x q = a := ((metric_frame hg f).pos x).invertible.self_apply_inverse a
  have he : fderiv ℝ f.act x q = (g (f.act x)).inverse a := by
    apply (hg.pos _).invertible.injective
    rw [(hg.pos _).invertible.self_apply_inverse]
    ext v
    obtain ⟨u, rfl⟩ := (f.invertible x).surjective v
    rw [ha, ← Curv.pullback_apply, hq]
  exact (ha q).symm.trans (congrArg a he)

theorem ray_energy_shift (hg : SmoothMetric g) (hw : w ⬝ᵥ w = 1)
    (hn : w ⬝ᵥ n = 0) (s : ℝ) :
    energy (pullback g (axial hw s).act ∘ ray w) (dotL n) =
      fun u => energy (g ∘ ray w) (dotL n) (s + u) := by
  funext u
  simp only [energy, dual, Function.comp_apply]
  rw [← axial_shift hw s]
  exact energy_invariant hg _ _ _ (frame_invariant_covector _ (axial_fix hw hn s) _)

theorem ray_energy_second (hg : SmoothMetric g) (hw : w ⬝ᵥ w = 1)
    (hn : w ⬝ᵥ n = 0) (s : ℝ) :
    HasDerivAt (deriv (energy (g ∘ ray w) (dotL n)))
      (dualSecond (jet (pullback g (axial hw s).act) 0) w n) s := by
  have h := centered_energy_second (metric_frame hg (axial hw s)) (ray_smooth w)
    (ray_zero w) (ray_vel w) (ray_accel w) n
  rw [ray_energy_shift hg hw hn s,
    show deriv (fun u => energy (g ∘ ray w) (dotL n) (s + u)) =
      (fun u => deriv (energy (g ∘ ray w) (dotL n)) (s + u)) from
        funext (deriv_comp_const_add _ _)] at h
  rw [← sub_self s] at h
  simpa only [add_sub_cancel] using h.comp_sub_const s s

end Lengths.Calib
