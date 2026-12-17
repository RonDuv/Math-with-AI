import Lengths.CalibGerm

/-!
# Local unit gradient potentials give unit geodesic germs

All equalities describing the potential need only hold on a neighborhood
of one point. The chart map is only required to be regular at that point.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Calib
open Curv
open scoped Curv.Cached

variable {b g : Field} {W Φ : V → V} {f : V → ℝ} {p : V} {β : ℝ → V} {t : ℝ}

/-- The unit equation differentiated in a transverse direction, together
with symmetry of the Hessian, gives the coordinate geodesic equation. -/
theorem connection_of_unit_gradient
    (hb : DifferentiableAt ℝ b p) (hi : (b p).IsInvertible)
    (hs : ∀ x y, b p x y = b p y x)
    (hw : DifferentiableAt ℝ W p) (hf : ContDiffAt ℝ 2 f p)
    (hd : ∀ᶠ q in 𝓝 p, ∀ v, b q (W q) v = fderiv ℝ f q v)
    (hu : ∀ᶠ q in 𝓝 p, b q (W q) (W q) = 1) :
    fderiv ℝ W p (W p) + connection b p (W p) (W p) = 0 := by
  have he : (fun q => b q (W q)) =ᶠ[𝓝 p] fderiv ℝ f := by
    filter_upwards [hd] with q hq
    exact ContinuousLinearMap.ext hq
  have hd' (u v : V) :
      fderiv ℝ b p u (W p) v + b p (fderiv ℝ W p u) v =
      fderiv ℝ (fderiv ℝ f) p u v := by
    have e := congrArg (fun L : V →L[ℝ] Cov => L u v) (he.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_clm_apply hb hw] at e
    rw [add_comm]
    exact e
  have e1 : (fun q => b q (W q) (W q)) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := hu
  have du (w : V) :
      fderiv ℝ b p w (W p) (W p) + b p (fderiv ℝ W p w) (W p) +
      b p (W p) (fderiv ℝ W p w) = 0 := by
    have e := congrArg (fun L : Cov => L w) (e1.fderiv_eq (𝕜 := ℝ))
    rw [deriv_pair hb hw hw, fderiv_const_apply] at e
    exact e
  apply hi.injective
  ext w
  rw [map_add, map_zero, add_apply, zero_apply, lower hi, koszul_apply]
  have hw' := du w
  rw [hs (W p) (fderiv ℝ W p w)] at hw'
  have he' := hd' (W p) w
  rw [hf.isSymmSndFDerivAt (by norm_num) (W p) w, ← hd' w (W p)] at he'
  linarith only [he', hw']

/-- Locally solving the gradient equation forces differentiability of
the velocity field whenever the metric is invertible at the point. -/
theorem differentiable_gradient_at
    (hb : ContDiffAt ℝ ∞ b p) (hi : (b p).IsInvertible)
    (hf : ContDiffAt ℝ 2 f p)
    (hd : ∀ᶠ q in 𝓝 p, ∀ v, b q (W q) v = fderiv ℝ f q v) :
    DifferentiableAt ℝ W p := by
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have hb' : ContDiffAt ℝ ∞ (fun q => (b q).inverse) p :=
    hi.contDiffAt_map_inverse.comp p hb
  have hW : W =ᶠ[𝓝 p] fun q => (b q).inverse (fderiv ℝ f q) := by
    filter_upwards [hd, hb.continuousAt.eventually hi.eventually_nhds] with q hq hiq
    rw [← show b q (W q) = fderiv ℝ f q from ContinuousLinearMap.ext hq,
      hiq.inverse_apply_self]
  exact ((diffAt_of_smooth hb').clm_apply (hf'.differentiableAt one_ne_zero)).congr_of_eventuallyEq hW

theorem UnitGeodesicAt.of_potential
    (hb : ContDiffAt ℝ ∞ b (β t)) (hi : (b (β t)).IsInvertible)
    (hs : ∀ x y, b (β t) x y = b (β t) y x)
    (hc : ContDiffAt ℝ ∞ β t) (hvel : deriv β =ᶠ[𝓝 t] W ∘ β)
    (hf : ContDiffAt ℝ 2 f (β t))
    (hd : ∀ᶠ q in 𝓝 (β t), ∀ v, b q (W q) v = fderiv ℝ f q v)
    (hu : ∀ᶠ q in 𝓝 (β t), b q (W q) (W q) = 1) :
    UnitGeodesicAt b β t := by
  have hw := differentiable_gradient_at hb hi hf hd
  refine ⟨hc, ?_, ?_⟩
  · rw [hvel.eq_of_nhds]
    exact hu.self_of_nhds
  · rw [hvel.deriv_eq, fderiv_comp_deriv t hw (diffAt_of_smooth hc), hvel.eq_of_nhds]
    exact connection_of_unit_gradient (diffAt_of_smooth hb) hi hs hw hf hd hu

/-- Use this constructor when the potential is given in a local parametrization
of the global chart. Regularity of the parametrization is only needed at β(t). -/
theorem UnitGeodesicAt.of_pullback_potential (hg : SmoothMetric g)
    (hΦ : ContDiffAt ℝ ∞ Φ (β t)) (hi : (fderiv ℝ Φ (β t)).IsInvertible)
    (hc : ContDiffAt ℝ ∞ β t) (hvel : deriv β =ᶠ[𝓝 t] W ∘ β)
    (hf : ContDiffAt ℝ 2 f (β t))
    (hd : ∀ᶠ q in 𝓝 (β t), ∀ v, pullback g Φ q (W q) v = fderiv ℝ f q v)
    (hu : ∀ᶠ q in 𝓝 (β t), pullback g Φ q (W q) (W q) = 1) :
    UnitGeodesicAt g (Φ ∘ β) t :=
  (UnitGeodesicAt.of_potential (smoothAt_pullback hg.smooth.contDiffAt hΦ)
    (positive_pullback (hg.pos _) hi).invertible (hg.symm.pullback Φ _)
    hc hvel hf hd hu).map hg hΦ hi

end Lengths.Calib
