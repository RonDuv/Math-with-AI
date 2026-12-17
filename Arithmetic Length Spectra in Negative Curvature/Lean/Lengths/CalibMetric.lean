import Lengths.Calib
import Lengths.CurvPinching
import Lengths.CurvStandard

/-!
# A single jet condition for all metric hypotheses

Take the intersection of the curvature and calibration neighborhoods.
Positive definiteness and the growth estimate follow from the lower
bound on the centered form. Thus no global hypothesis on the candidate
field is needed beyond smoothness, symmetry, and the jet estimate.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Calib
open Hyp
open Curv (SmoothMetric jet pullback)
open scoped Curv.Cached

variable {g : Curv.Field}

theorem Close.lower (hj : Close g) (x u : V) :
    3/4 * gH x u u ≤ g x u u := by
  let f := boost x
  obtain ⟨v, rfl⟩ := (f.invertible 0).surjective u
  have e : f.act 0 = x := boost_zero x
  have h := form_lower (hj f) v
  change 3/4 * (v ⬝ᵥ v) ≤ pullback g f.act 0 v v at h
  rw [Curv.pullback_apply, e] at h
  have he := f.gH_act 0 v v
  rw [e, gH_zero] at he
  rwa [he]

theorem Close.pos (hj : Close g) (x : V) : Curv.Positive (g x) :=
  fun v hv => (mul_pos (by norm_num) (gH_pos x hv)).trans_le (hj.lower x v)

theorem Close.metric (hj : Close g) (hc : ContDiff ℝ ∞ g) (hs : Curv.Symmetric g) :
    SmoothMetric g := ⟨hc, hs, hj.pos⟩

theorem Close.growth (hj : Close g) (x v : V) :
    ‖v‖ ≤ 2 * (1 + ‖x‖) * Real.sqrt (g x v v) := by
  have hp : 0 ≤ g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hj.pos x v hv).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hp]
  have h1 : (1 + x ⬝ᵥ x) * (4/3) ≤ (2 * (1 + ‖x‖))^2 := by
    nlinarith only [dot_le_norm_sq x, norm_nonneg x]
  have h2 : gH x v v ≤ 4/3 * g x v v := by linarith only [hj.lower x v]
  calc
    _ ≤ v ⬝ᵥ v := norm_sq_le_dot v
    _ ≤ (1 + x ⬝ᵥ x) * gH x v v := gH_lower x v
    _ ≤ (1 + x ⬝ᵥ x) * (4/3 * g x v v) := mul_le_mul_of_nonneg_left h2 (time_base_pos x).le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hp

def chart (hg : SmoothMetric g) (hj : Close g) : ChartMetric 3 where
  g x u v := g x u v
  sym := hg.symBil_metric
  pos := hg.pos
  cont := ((hg.smooth.continuous.comp continuous_fst).clm_apply
    continuous_snd.fst).clm_apply continuous_snd.snd
  C := 2
  C_pos := by norm_num
  growth := hj.growth

theorem chart_eq (hg : SmoothMetric g) (hj : Close g) (x u v : V) :
    (chart hg hj).g x u v = g x u v := rfl

theorem chart_pinched (hg : SmoothMetric g) (hj : Close g)
    (hk : ∀ f : Frame, jet (pullback g f.act) 0 ∈ Curv.neighborhood) :
    Pinched (chart hg hj).Point := by
  refine (chart hg hj).pinched (a := 1/2) (b := 2) (by norm_num) (by norm_num)
    (by norm_num) (Curv.symbols g) ?_ ?_
  · intro k u v
    exact ⟨contDiff_infty.mp ((hg.smooth.clm_apply contDiff_const).clm_apply contDiff_const) k,
      contDiff_infty.mp (hg.symbols_smooth u v) k⟩
  · intro p
    exact hg.atPoint _ rfl rfl ⟨(boost p).act, boost_zero p, (boost p).smooth.contDiffAt,
      (boost p).invertible _, hk _⟩

def admissible : Set Curv.Jet := neighborhood ∩ Curv.neighborhood

theorem admissible_mem_nhds : admissible ∈ 𝓝 (jet base 0) := by
  have hj := Curv.standardJet_of_hyperbolic base_metric.smooth (fun _ _ _ => rfl)
  exact inter_mem (neighborhood_mem_nhds hj) (Curv.neighborhood_mem_nhds hj)

theorem admissible_radius :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : Curv.Jet, ‖j - jet base 0‖ < ε → j ∈ admissible := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp admissible_mem_nhds
  refine ⟨ε, hε, fun j hj => hs ?_⟩
  rwa [Metric.mem_ball, dist_eq_norm_sub]

theorem geometry (hc : ContDiff ℝ ∞ g) (hs : Curv.Symmetric g)
    (hj : ∀ f : Frame, jet (pullback g f.act) 0 ∈ admissible) :
    SmoothMetric g ∧ ∃ M : ChartMetric 3, (∀ x u v, M.g x u v = g x u v) ∧ Pinched M.Point ∧
      ∀ γ : ℝ → V, UnitGeodesic g γ → Isometry (fun t => M.point (γ t)) := by
  have h : Close g := fun f => (hj f).1
  have hg := h.metric hc hs
  exact ⟨hg, chart hg h, chart_eq hg h, chart_pinched hg h (fun f => (hj f).2),
    fun _ => line_isometry hg h _ (chart_eq hg h)⟩

end Lengths.Calib
