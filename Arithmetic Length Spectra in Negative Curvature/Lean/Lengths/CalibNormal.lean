import Lengths.CalibBarrier
import Lengths.CalibGerm
import Lengths.Frame

/-!
# The Lorentzian representative of the momentum and its derivative

For each point x, the tangent hyperplane on the hyperboloid represents
every covector in the global spatial coordinates uniquely. The derivative
of the representative along a unit geodesic is computed in a frame
centered at the time of interest.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
namespace Lengths.Calib
open Hyp
open Curv (Cov SmoothMetric connection lower koszul_apply diffAt_of_smooth pullback)
open scoped Curv.Cached

theorem dotL_inv : dotL.IsInvertible :=
  Curv.Positive.invertible (b := dotL) (fun _ hv => dot_pos hv)

def represent (x : V) (a : Cov) : A :=
  (time x * a x, dotL.inverse a + a x • x)

@[simp] theorem dotL_inverse_apply (a : Cov) (v : V) : dotL.inverse a ⬝ᵥ v = a v :=
  congrArg (fun L : Cov => L v) (dotL_inv.self_apply_inverse a)

theorem lor_pt_represent (x : V) (a : Cov) : lor (pt x) (represent x a) = 0 := by
  rw [lor_comm]
  simp only [lor, represent, pt_snd, pt_fst, add_dotProduct, dotL_inverse_apply,
    smul_dotProduct, smul_eq_mul]
  linear_combination -(a x) * time_sq x

theorem lor_tan_represent (x : V) (a : Cov) (v : V) :
    lor (tan x v) (represent x a) = a v := by
  rw [lor_comm]
  simp only [lor, represent, tan_snd, tan_fst, add_dotProduct, dotL_inverse_apply,
    smul_dotProduct, smul_eq_mul]
  have ht := (time_pos x).ne'
  field_simp
  ring

theorem represent_unique {x : V} {a : Cov} {N : A} (h0 : lor (pt x) N = 0)
    (h : ∀ v, lor (tan x v) N = a v) : N = represent x a := by
  let D := N - represent x a
  have hD : tan x D.2 = D := tan_of_lor (by
    rw [show D = N - represent x a from rfl, lor_sub, h0, lor_pt_represent, sub_self])
  have hzero : gH x D.2 D.2 = 0 := by
    rw [← lor_tan, hD]
    have haux : lor (tan x D.2) D = 0 := by
      conv_rhs => rw [← sub_self (a D.2)]
      rw [show D = N - represent x a from rfl, lor_sub, h, lor_tan_represent]
    rwa [hD] at haux
  have hs : D.2 = 0 := by
    by_contra hne
    exact (gH_pos x hne).ne' hzero
  apply sub_eq_zero.mp
  change D = 0
  rw [← hD, hs]
  simp [tan]

variable {g : Curv.Field} {γ : ℝ → V} {t : ℝ}

def momentum (g : Curv.Field) (γ : ℝ → V) (t : ℝ) : Cov :=
  g (γ t) (deriv γ t)

def normal (g : Curv.Field) (γ : ℝ → V) (t : ℝ) : A :=
  represent (γ t) (momentum g γ t)

theorem normal_zero (g : Curv.Field) (γ : ℝ → V) (t : ℝ) :
    lor (pt (γ t)) (normal g γ t) = 0 := lor_pt_represent _ _

theorem normal_dual (g : Curv.Field) (γ : ℝ → V) (t : ℝ) (v : V) :
    lor (tan (γ t) v) (normal g γ t) = g (γ t) (deriv γ t) v := lor_tan_represent _ _ _

theorem momentum_diffAt (hg : SmoothMetric g) (hc : ContDiffAt ℝ ∞ γ t) :
    DifferentiableAt ℝ (momentum g γ) t :=
  ((diffAt_of_smooth hg.smooth.contDiffAt).comp t (diffAt_of_smooth hc)).clm_apply (dvelocity hc)

theorem normal_diffAt (hg : SmoothMetric g) (hc : ContDiffAt ℝ ∞ γ t) :
    DifferentiableAt ℝ (normal g γ) t := by
  have hm := momentum_diffAt hg hc
  have hγ := diffAt_of_smooth hc
  have hp := hm.clm_apply hγ
  exact (((diffAt_of_smooth smooth_time.contDiffAt).comp t hγ).mul hp).prodMk
    ((dotL.inverse.differentiableAt.comp t hm).add (hp.smul hγ))

theorem momentum_deriv (hg : SmoothMetric g) (h : UnitGeodesicAt g γ t) (w : V) :
    deriv (momentum g γ) t w = 1/2 * fderiv ℝ g (γ t) w (deriv γ t) (deriv γ t) := by
  change deriv (fun u => (g ∘ γ) u (deriv γ u)) t w = _
  have hd := diffAt_of_smooth (hg.smooth.contDiffAt (x := γ t))
  have hc := diffAt_of_smooth h.smooth
  rw [deriv_clm_apply (hd.comp t hc) (dvelocity h.smooth), fderiv_comp_deriv t hd hc,
    add_apply, Function.comp_apply]
  have hacc := eq_neg_of_add_eq_zero_left h.equation
  rw [hacc, map_neg, neg_apply, lower (hg.pos _).invertible, koszul_apply]
  ring

theorem normal_centered (h0 : γ t = 0) :
    normal g γ t = (0, dotL.inverse (momentum g γ t)) := by
  simp [normal, represent, h0]

theorem normal_deriv_centered (hg : SmoothMetric g) (h : UnitGeodesicAt g γ t)
    (h0 : γ t = 0) :
    deriv (normal g γ) t = (1, dotL.inverse (deriv (momentum g γ) t)) := by
  have hm := (momentum_diffAt hg h.smooth).hasDerivAt
  have hγ := (diffAt_of_smooth h.smooth).hasDerivAt
  have ha := hm.clm_apply hγ
  have hT := (diffAt_of_smooth smooth_time.contDiffAt).hasFDerivAt.comp_hasDerivAt t hγ
  have hv := dotL.inverse.hasFDerivAt.comp_hasDerivAt t hm
  have hh := (hT.mul ha).prodMk (hv.add (ha.smul hγ))
  change HasDerivAt (normal g γ) _ t at hh
  have hu : momentum g γ t (deriv γ t) = 1 := h.unit
  rw [hh.deriv]
  simp only [Function.comp_apply, hu, h0, map_zero, time_zero, zero_smul, smul_zero,
    mul_zero, one_mul, add_zero, zero_add]

theorem normal_comp (g : Curv.Field) (f : Frame) (hc : DifferentiableAt ℝ γ t) :
    normal g (f.act ∘ γ) t = f.L (normal (pullback g f.act) γ t) := by
  symm
  apply represent_unique
  · rw [Function.comp_apply, f.pt_act, f.iso, normal_zero]
  · intro v
    obtain ⟨u, rfl⟩ := (f.invertible (γ t)).surjective v
    rw [Function.comp_apply, f.tan_act, f.iso, normal_dual, momentum,
      fderiv_comp_deriv t (f.diff _) hc]
    rfl

theorem metric_frame (hg : SmoothMetric g) (f : Frame) : SmoothMetric (pullback g f.act) :=
  ⟨Curv.smooth_pullback hg.smooth f.smooth, hg.symm.pullback f.act,
    fun p => Curv.positive_pullback (hg.pos _) (f.invertible p)⟩

theorem normal_deriv_comp (hg : SmoothMetric g) (f : Frame) (hc : ContDiff ℝ ∞ γ)
    (t : ℝ) :
    deriv (normal g (f.act ∘ γ)) t = f.L (deriv (normal (pullback g f.act) γ) t) := by
  have he : normal g (f.act ∘ γ) = f.L ∘ (normal (pullback g f.act) γ) :=
    funext fun u => normal_comp g f (hc.differentiable (by simp) u)
  rw [he]
  exact (f.L.hasFDerivAt.comp_hasDerivAt t
    (normal_diffAt (metric_frame hg f) hc.contDiffAt).hasDerivAt).deriv

theorem UnitGeodesic.recenter (h : UnitGeodesic g γ) (hg : SmoothMetric g) (f : Frame) :
    UnitGeodesic (pullback g f.act) (f.symm.act ∘ γ) := by
  have he : pullback (pullback g f.act) f.symm.act = g := by
    rw [← Curv.pullback_comp g f.diff f.symm.diff,
      show f.act ∘ f.symm.act = id from funext f.act_symm_act]
    ext p v w
    rw [Curv.pullback_apply, fderiv_id]
    rfl
  intro t
  exact ((h t).congr_metric (Filter.EventuallyEq.of_eq he)).map
    (metric_frame hg f) f.symm.smooth.contDiffAt (f.symm.invertible _)

end Lengths.Calib
