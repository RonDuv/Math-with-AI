import Lengths.CalibNormal
import Lengths.CurvCompact

/-!
# One neighborhood controlling normal size and hyperplane convexity

The dual energy of a fixed spatial covector dotL n has second derivative
dualSecond along any hyperbolic unit line through zero with tangent w.
At the standard metric jet this vanishes whenever w is perpendicular
to n. Compactness makes the estimate uniform over these vectors.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Calib
open Hyp
open Curv (Cov Form Jet StandardJet SmoothMetric jet pullback)
open scoped Curv.Cached

def dualSecond (j : Jet) (w n : V) : ℝ :=
  let q := j.1.inverse (dotL n)
  2 * j.2.1 w q (j.1.inverse (j.2.1 w q)) - j.2.2 w w q q

def vectors : Set (V × V) :=
  {q | q.1 ⬝ᵥ q.1 = 1 ∧ q.2 ⬝ᵥ q.2 ≤ 4 ∧ q.1 ⬝ᵥ q.2 = 0}

theorem compact_vectors : IsCompact vectors := by
  have h₁ : Continuous (fun q : V × V => q.1 ⬝ᵥ q.1) :=
    (smooth_dot (n := ∞) contDiff_fst contDiff_fst).continuous
  have h₂ : Continuous (fun q : V × V => q.2 ⬝ᵥ q.2) :=
    (smooth_dot (n := ∞) contDiff_snd contDiff_snd).continuous
  have h₃ : Continuous (fun q : V × V => q.1 ⬝ᵥ q.2) :=
    (smooth_dot (n := ∞) contDiff_fst contDiff_snd).continuous
  have hc : IsClosed vectors :=
    (isClosed_eq h₁ continuous_const).inter
      ((isClosed_le h₂ continuous_const).inter (isClosed_eq h₃ continuous_const))
  have hu : ∀ u : V, u ⬝ᵥ u ≤ 4 → u ∈ Metric.closedBall (0 : V) 2 := by
    intro u h
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_sq_le_dot u]
  have hb := isCompact_closedBall (0 : V) 2
  exact (hb.prod hb).of_isClosed_subset hc fun q hq =>
    ⟨hu _ (by rw [hq.1]; norm_num), hu _ hq.2.1⟩

theorem standard_dot {j : Jet} (hj : StandardJet j) : j.1 = dotL :=
  ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext (hj.1 u)

theorem dualSecond_standard {j : Jet} (hj : StandardJet j) {q : V × V}
    (hq : q ∈ vectors) : dualSecond j q.1 q.2 = 0 := by
  simp [dualSecond, standard_dot hj, dotL_inv.inverse_apply_self, hj.2.1, hj.2.2, hq.2.2]

theorem dualSecond_continuousAt {E : Type} [TopologicalSpace E] {x : E}
    {j : E → Jet} {w n : E → V}
    (hj : ContinuousAt j x) (hi : (j x).1.IsInvertible)
    (hw : ContinuousAt w x) (hn : ContinuousAt n x) :
    ContinuousAt (fun z => dualSecond (j z) (w z) (n z)) x := by
  have hinv : ContinuousAt ContinuousLinearMap.inverse (j x).1 :=
    (hi.contDiffAt_map_inverse (n := ∞)).continuousAt
  have hq := (hinv.comp (f := fun z => (j z).1) hj.fst).clm_apply (dotL.continuous.continuousAt.comp hn)
  have hD := (hj.snd.fst.clm_apply hw).clm_apply hq
  exact (continuousAt_const.mul (hD.clm_apply ((hinv.comp (f := fun z => (j z).1) hj.fst).clm_apply hD))).sub
    ((((hj.snd.snd.clm_apply hw).clm_apply hw).clm_apply hq).clm_apply hq)

def neighborhood : Set Jet :=
  {j | ‖j.1 - dotL‖ < 1/4 ∧ ‖j.2.1‖ < 1/2 ∧ ∀ q ∈ vectors, dualSecond j q.1 q.2 < 1/2}

theorem neighborhood_mem_nhds {j : Jet} (hj : StandardJet j) :
    neighborhood ∈ 𝓝 j := by
  have h0 : ∀ᶠ k : Jet in 𝓝 j, ‖k.1 - dotL‖ < 1/4 :=
    (continuousAt_fst.sub continuousAt_const).norm.eventually_lt continuousAt_const
      (by simp [standard_dot hj])
  have h1 : ∀ᶠ k : Jet in 𝓝 j, ‖k.2.1‖ < 1/2 :=
    continuousAt_snd.fst.norm.eventually_lt continuousAt_const (by simp [hj.2.1])
  refine h0.and (h1.and (compact_vectors.eventually_forall_of_forall_eventually
    (P := fun k q => dualSecond k q.1 q.2 < 1/2) ?_))
  intro q hq
  have hj' : ContinuousAt (fun z : Jet × (V × V) => z.1) (j, q) := continuousAt_fst
  have hw : ContinuousAt (fun z : Jet × (V × V) => z.2.1) (j, q) := continuousAt_snd.fst
  have hn : ContinuousAt (fun z : Jet × (V × V) => z.2.2) (j, q) := continuousAt_snd.snd
  exact (dualSecond_continuousAt hj' hj.invertible hw hn).eventually_lt continuousAt_const
    (by change dualSecond j q.1 q.2 < 1/2
        rw [dualSecond_standard hj hq]
        norm_num)

variable {j : Jet}

theorem form_error (hj : j ∈ neighborhood) (u v : V) :
    |j.1 u v - u ⬝ᵥ v| ≤ 1/4 * ‖u‖ * ‖v‖ := by
  have h := (j.1 - dotL).le_of_opNorm₂_le_of_le hj.1.le (le_refl ‖u‖) (le_refl ‖v‖)
  rw [Real.norm_eq_abs] at h
  exact h

theorem form_lower (hj : j ∈ neighborhood) (u : V) :
    3/4 * (u ⬝ᵥ u) ≤ j.1 u u := by
  nlinarith only [(abs_le.mp (form_error hj u u)).1, norm_sq_le_dot u]

theorem unit_norm (hj : j ∈ neighborhood) {u : V} (hu : j.1 u u = 1) :
    u ⬝ᵥ u ≤ 2 := by
  linarith only [form_lower hj u, hu]

theorem normal_size (hj : j ∈ neighborhood) {u n : V} (hu : j.1 u u = 1)
    (hn : ∀ v, n ⬝ᵥ v = j.1 u v) : n ⬝ᵥ n ≤ 4 := by
  have hd := dot_nn (u - n)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm n u] at hd
  nlinarith only [hd, unit_norm hj hu, hn n, (abs_le.mp (form_error hj u n)).2,
    sq_nonneg (‖u‖ - ‖n‖), norm_sq_le_dot u, norm_sq_le_dot n]

theorem normal_deriv_size (hj : j ∈ neighborhood) {u b : V} (hu : j.1 u u = 1)
    (hb : ∀ v, b ⬝ᵥ v = 1/2 * j.2.1 v u u) : b ⬝ᵥ b ≤ 1/4 := by
  have h := (j.2.1 b).le_of_opNorm₂_le_of_le
    (j.2.1.le_of_opNorm_le hj.2.1.le b) (le_refl ‖u‖) (le_refl ‖u‖)
  rw [Real.norm_eq_abs] at h
  have hu' := (norm_sq_le_dot u).trans (unit_norm hj hu)
  have h' : b ⬝ᵥ b ≤ 1/2 * ‖b‖ := by
    nlinarith only [hb b, (abs_le.mp h).2, mul_le_mul_of_nonneg_left hu' (norm_nonneg b)]
  have h'' : ‖b‖ ≤ 1/2 := by
    nlinarith only [h', norm_sq_le_dot b, norm_nonneg b]
  linarith only [h', h'']

theorem lor_deriv_bound {b : V} (hb : b ⬝ᵥ b ≤ 1/4) (x : V) :
    lor (pt x) (1,b) ≤ -(1/2) := by
  have hs : (x ⬝ᵥ b)^2 ≤ (time x/2)^2 := by
    nlinarith only [dot_sq_le x b, time_sq x, mul_le_mul_of_nonneg_left hb (dot_nn x)]
  have hx := le_of_sq_le_sq hs (half_pos (time_pos x)).le
  simp only [lor, pt_snd, pt_fst, mul_one]
  linarith only [hx, one_le_time x]

/-- Uniform jet control in every Lorentz frame. -/
def Close (g : Curv.Field) : Prop :=
  ∀ f : Frame, jet (pullback g f.act) 0 ∈ neighborhood

variable {g : Curv.Field}

theorem Close.centered (h : Close g) : jet g 0 ∈ neighborhood := by
  have hf : pullback g Frame.refl.act = g := by
    ext x u v
    rw [Frame.refl_act, Curv.pullback_apply, fderiv_id]
    rfl
  simpa only [hf] using h Frame.refl

theorem Close.recenter (h : Close g) (f : Frame) : Close (pullback g f.act) := by
  intro k
  rw [← Curv.pullback_comp g f.diff k.diff, ← f.comp_act]
  exact h (f.comp k)

/-- Centered data for a normal and its time derivative at a unit geodesic. -/
def Center (g : Curv.Field) (n b : V) : Prop :=
  ∃ T, g 0 T T = 1 ∧ dotL n = g 0 T ∧
    ∀ w, b ⬝ᵥ w = 1/2 * fderiv ℝ g 0 w T T

theorem center_of_geodesic {γ : ℝ → V} {t : ℝ} (hg : SmoothMetric g)
    (h : UnitGeodesicAt g γ t) (hz : γ t = 0) :
    ∃ n b, normal g γ t = (0,n) ∧ deriv (normal g γ) t = (1,b) ∧ Center g n b := by
  refine ⟨_, _, normal_centered hz, normal_deriv_centered hg h hz, deriv γ t, ?_, ?_, ?_⟩
  · simpa only [hz] using h.unit
  · rw [dotL_inv.self_apply_inverse, momentum, hz]
  · intro w
    rw [dotL_inverse_apply, momentum_deriv hg h, hz]

variable {n b : V}

theorem Center.norm_le (h : Center g n b) (hj : Close g) : n ⬝ᵥ n ≤ 4 := by
  obtain ⟨T, hu, hn, -⟩ := h
  exact normal_size hj.centered (u := T) hu (fun v => congrArg (fun k : Cov => k v) hn)

theorem Center.deriv_bound (h : Center g n b) (hj : Close g) (x : V) :
    lor (pt x) (1,b) ≤ -(1/2) := by
  obtain ⟨T, hu, -, hb⟩ := h
  exact lor_deriv_bound (normal_deriv_size hj.centered (u := T) hu hb) x

end Lengths.Calib
