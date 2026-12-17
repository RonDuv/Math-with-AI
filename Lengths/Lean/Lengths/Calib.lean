import Lengths.CalibConvex
import Lengths.CalibPotential

/-!
# Unit geodesics minimize for a uniform two-jet perturbation

Direct proof for spatial coordinates on the future hyperboloid. The
metric distance is the infimum over the given finite concatenations of
C¹ arcs. The proof uses a moving hyperplane barrier, comparison in
Lorentz frames, and a convexity estimate for the dual energy.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Calib
open Hyp
open Curv (SmoothMetric jet pullback diffAt_of_smooth)
open scoped Curv.Cached

variable {g : Curv.Field} {γ : ℝ → V}

/-- Transfer the centered estimates back to the original global chart.
The chosen frame is held fixed for differentiation in the time variable. -/
theorem normal_estimates (hg : SmoothMetric g) (hj : Close g) (h : UnitGeodesic g γ)
    (t : ℝ) (x : V) :
    lor (pt x) (deriv (normal g γ) t) ≤ -(1/2) ∧
      (lor (pt x) (normal g γ t) = 0 → ∀ v, lor (tan x v) (normal g γ t) ≤
        -lor (pt x) (deriv (normal g γ) t) * Real.sqrt (g x v v)) := by
  let f := boost (γ t)
  let β := f.symm.act ∘ γ
  have e : f.act ∘ β = γ := funext fun s => f.act_symm_act (γ s)
  have e0 : β t = 0 := by
    change f.symm.act (γ t) = 0
    calc
      _ = f.symm.act (f.act 0) := by rw [show f.act 0 = γ t from boost_zero _]
      _ = _ := f.symm_act_act 0
  have hb : UnitGeodesic (pullback g f.act) β := h.recenter hg f
  have hG := metric_frame hg f
  have hJ := hj.recenter f
  obtain ⟨n, b, hn, hd, hc⟩ := center_of_geodesic hG (hb t) e0
  have en := normal_comp g f (diffAt_of_smooth (hb t).smooth)
  have ed := normal_deriv_comp hg f hb.smooth t
  rw [e, hn] at en
  rw [e, hd] at ed
  obtain ⟨y, rfl⟩ : ∃ y, f.act y = x := ⟨f.symm.act x, f.act_symm_act x⟩
  rw [en, ed, f.pt_act, f.iso, f.iso]
  refine ⟨hc.deriv_bound hJ y, ?_⟩
  intro hzero v
  obtain ⟨u, rfl⟩ := (f.invertible y).surjective v
  rw [f.tan_act, f.iso]
  exact hc.barrier hG hJ hzero u

/-- Every unit geodesic for a uniformly close smooth metric is a line
for the associated global length distance. -/
theorem line_isometry (hg : SmoothMetric g) (hj : Close g)
    (M : ChartMetric 3) (he : ∀ x u v, M.g x u v = g x u v)
    (h : UnitGeodesic g γ) : Isometry (fun t => M.point (γ t)) := by
  refine level_isometry M γ (h.smooth.of_le (by simp)) ?_ (normal g γ)
    (fun t => normal_diffAt hg (h t).smooth) (normal_zero g γ)
    (fun t x => (normal_estimates hg hj h t x).1) ?_
  · intro t
    rw [he, (h t).unit]
  · intro t x hx v
    rw [ChartMetric.speed, he]
    exact (normal_estimates hg hj h t x).2 hx v

/-- Existential version for choosing a single neighborhood jointly
with curvature, comparison or other independent jet conditions. -/
theorem calibration_neighborhood {j : Curv.Jet} (hj : Curv.StandardJet j) :
    ∃ U ∈ 𝓝 j, ∀ G : Curv.Field, SmoothMetric G →
      (∀ f : Frame, jet (pullback G f.act) 0 ∈ U) →
      ∀ M : ChartMetric 3, (∀ x u v, M.g x u v = G x u v) →
      ∀ α : ℝ → V, UnitGeodesic G α → Isometry (fun t => M.point (α t)) :=
  ⟨neighborhood, neighborhood_mem_nhds hj,
    fun _ hg hc M he _ h => line_isometry hg hc M he h⟩

end Lengths.Calib
