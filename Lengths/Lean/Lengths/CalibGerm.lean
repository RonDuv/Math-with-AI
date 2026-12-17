import Lengths.CurvTransport
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The unit geodesic equation as a property of germs

Use the Levi-Civita connection associated to the given bundled metric.
All assertions are local at a single time. They may therefore be used
on pieces of a path that agree in a neighborhood of every seam.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Calib
open Curv
open scoped Curv.Cached

structure UnitGeodesicAt (g : Field) (γ : ℝ → V) (t : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ γ t
  unit : g (γ t) (deriv γ t) (deriv γ t) = 1
  equation : deriv (deriv γ) t + connection g (γ t) (deriv γ t) (deriv γ t) = 0

def UnitGeodesic (g : Field) (γ : ℝ → V) : Prop := ∀ t, UnitGeodesicAt g γ t

variable {g : Field} {α β γ : ℝ → V} {t : ℝ}

theorem UnitGeodesic.smooth (h : UnitGeodesic g γ) : ContDiff ℝ ∞ γ :=
  contDiff_iff_contDiffAt.mpr fun t => (h t).smooth

theorem UnitGeodesicAt.congr (h : UnitGeodesicAt g β t) (e : α =ᶠ[𝓝 t] β) :
    UnitGeodesicAt g α t := by
  refine ⟨h.smooth.congr_of_eventuallyEq e, ?_, ?_⟩
  · rw [e.eq_of_nhds, e.deriv_eq]
    exact h.unit
  · rw [e.eq_of_nhds, e.deriv_eq, e.deriv.deriv_eq]
    exact h.equation

theorem UnitGeodesicAt.congr_metric {G : Field} (h : UnitGeodesicAt g γ t)
    (e : G =ᶠ[𝓝 (γ t)] g) : UnitGeodesicAt G γ t := by
  refine ⟨h.smooth, ?_, ?_⟩
  · rw [e.eq_of_nhds]
    exact h.unit
  · rw [connection, e.eq_of_nhds, e.fderiv_eq]
    exact h.equation

theorem UnitGeodesicAt.shift (t r : ℝ) (h : UnitGeodesicAt g γ (t - r)) :
    UnitGeodesicAt g (fun s => γ (s - r)) t := by
  have hd : deriv (fun s => γ (s - r)) = fun s => deriv γ (s - r) :=
    funext (deriv_comp_sub_const γ r)
  refine ⟨h.smooth.comp t (contDiffAt_id.sub contDiffAt_const), ?_, ?_⟩
  · rw [hd]
    exact h.unit
  · rw [hd, deriv_comp_sub_const]
    exact h.equation

theorem UnitGeodesicAt.flip (t r : ℝ) (h : UnitGeodesicAt g γ (r - t)) :
    UnitGeodesicAt g (fun s => γ (r - s)) t := by
  have hd : deriv (fun s => γ (r - s)) = fun s => -deriv γ (r - s) :=
    funext (deriv_comp_const_sub γ r)
  refine ⟨h.smooth.comp t (contDiffAt_const.sub contDiffAt_id), ?_, ?_⟩
  · rw [hd]
    simp only [map_neg, neg_apply, neg_neg]
    exact h.unit
  · rw [hd, deriv.fun_neg, deriv_comp_const_sub]
    simp only [map_neg, neg_apply, neg_neg]
    exact h.equation

theorem dvelocity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hc : ContDiffAt ℝ ∞ γ t) : DifferentiableAt ℝ (deriv γ) t :=
  diffAt_of_smooth (hc.derivWithin (by simp))

/-- Chain rule for the coordinate acceleration at one time. -/
theorem accel_comp {f : V → V} (hf : ContDiffAt ℝ ∞ f (γ t)) (hc : ContDiffAt ℝ ∞ γ t) :
    deriv (deriv (f ∘ γ)) t =
      fderiv ℝ (fderiv ℝ f) (γ t) (deriv γ t) (deriv γ t) +
      fderiv ℝ f (γ t) (deriv (deriv γ) t) := by
  have hf1 : ContDiffAt ℝ 1 f (γ t) := hf.of_le (by simp)
  have hc1 : ContDiffAt ℝ 1 γ t := hc.of_le (by simp)
  have hvel : deriv (f ∘ γ) =ᶠ[𝓝 t]
      (fun s => (fderiv ℝ f ∘ γ) s (deriv γ s)) := by
    filter_upwards [hc1.eventually (by simp), hc.continuousAt.eventually
      (hf1.eventually (by simp))] with s hs hs'
    exact fderiv_comp_deriv s (hs'.differentiableAt one_ne_zero)
      (hs.differentiableAt one_ne_zero)
  have hf' := diffAt_of_smooth (smoothAt_deriv hf)
  have hγ := diffAt_of_smooth hc
  rw [hvel.deriv_eq, deriv_clm_apply (hf'.comp t hγ) (dvelocity hc),
    fderiv_comp_deriv t hf' hγ]
  rfl

theorem UnitGeodesicAt.map {f : V → V}
    (h : UnitGeodesicAt (pullback g f) γ t) (hg : SmoothMetric g)
    (hf : ContDiffAt ℝ ∞ f (γ t)) (hi : (fderiv ℝ f (γ t)).IsInvertible) :
    UnitGeodesicAt g (f ∘ γ) t := by
  have hv := fderiv_comp_deriv t (diffAt_of_smooth hf) (diffAt_of_smooth h.smooth)
  refine ⟨hf.comp t h.smooth, ?_, ?_⟩
  · rw [hv]
    exact h.unit
  · rw [hv, accel_comp hf h.smooth, Function.comp_apply]
    have he := congrArg (fderiv ℝ f (γ t)) h.equation
    rw [map_add, map_zero, connection_pullback hg (hf.of_le (by simp)) hi] at he
    rw [add_comm _ (fderiv ℝ f _ _), add_assoc, add_comm (fderiv ℝ (fderiv ℝ f) _ _ _)]
    exact he

theorem UnitGeodesicAt.map_isometry {f : V → V} (h : UnitGeodesicAt g γ t)
    (hg : SmoothMetric g) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ x, (fderiv ℝ f x).IsInvertible) (he : pullback g f = g) :
    UnitGeodesicAt g (f ∘ γ) t :=
  (h.congr_metric (Filter.EventuallyEq.of_eq he)).map hg hf.contDiffAt (hi _)

end Lengths.Calib
