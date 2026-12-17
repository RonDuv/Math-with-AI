import Lengths.Distance
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A barrier criterion for isometric lines

A one-parameter family of zero sets can be used directly, with no global
choice of the parameter through a given point. We compare each path with
the family while increasing its parameter slightly faster than arc length.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace Lengths.ChartMetric

/-- A continuous scalar function cannot cross back up through zero if
the derivative at every zero is strictly negative. -/
theorem neg_of_nonpos_of_neg_deriv_at_zeros {f : ℝ → ℝ}
    (hc : Continuous f) (h0 : f 0 ≤ 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, f u = 0 → ∃ d < 0, HasDerivAt f d u) :
    f 1 < 0 := by
  have hr : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < 0 := by
    rcases h0.lt_or_eq with ht | ht
    · exact (hc.continuousAt.continuousWithinAt).eventually (gt_mem_nhds ht)
    obtain ⟨d, hneg, hf⟩ := hd 0 (left_mem_Icc.mpr zero_le_one) ht
    have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    filter_upwards [hs.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
    exact ((slope_neg_iff_of_le hx0.le).mp hx).trans_eq ht
  obtain ⟨c, hc₀, hfc⟩ := (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one) |>.and hr).exists
  by_contra! hb
  let K := Icc c 1 ∩ {x | 0 ≤ f x}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  obtain ⟨u, ⟨hu,hfu⟩, hmin⟩ := hk.exists_isLeast ⟨1, right_mem_Icc.mpr hc₀.2.le, hb⟩
  have hcu : c < u := hu.1.lt_of_ne (by
    intro he
    subst u
    exact hfc.not_ge hfu)
  have hl : ∀ᶠ x in 𝓝[<] u, 0 < f x := by
    rcases (show 0 ≤ f u from hfu).lt_or_eq with ht | ht
    · exact (hc.continuousAt.continuousWithinAt).eventually (lt_mem_nhds ht)
    obtain ⟨d, hneg, hf⟩ := hd u ⟨hc₀.1.le.trans hu.1, hu.2⟩ ht.symm
    have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
    filter_upwards [hs.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with x hx (hxu : x < u)
    have hslope : slope f x u < 0 := by rw [slope_comm]; exact hx
    exact ht.trans_lt ((slope_neg_iff_of_le hxu.le).mp hslope)
  obtain ⟨t, htu, hft⟩ := (eventually_mem_set.mpr (Ioo_mem_nhdsLT hcu) |>.and hl).exists
  exact htu.2.not_ge (hmin (show t ∈ K from ⟨⟨htu.1.le, htu.2.le.trans hu.2⟩, hft.le⟩))

variable {n : ℕ} (M : ChartMetric n)

/-- At zero, increasing the time variable faster than geometric speed
must make the defining function strictly decrease. -/
def Barrier (F : ℝ × Vec n → ℝ) : Prop :=
  Continuous F ∧ ∀ t x, F (t, x) = 0 →
    ∃ L : (ℝ × Vec n) →L[ℝ] ℝ, HasFDerivAt F L (t, x) ∧
      ∀ v r, M.speed x v < r → L (r, v) < 0

theorem barrier_curve {F : ℝ × Vec n → ℝ} (h : M.Barrier F)
    {γ : ℝ → Vec n} (hc : ContDiff ℝ 1 γ) {a b : ℝ} (ha : F (a, γ 0) ≤ 0)
    (hb : M.length γ < b - a) : F (b, γ 1) < 0 := by
  let s := fun t => M.speed (γ t) (deriv γ t)
  let δ := b - a - M.length γ
  have hδ : 0 < δ := sub_pos.mpr hb
  let T := fun u : ℝ => (a + ∫ t in (0 : ℝ)..u, s t) + δ * u
  have hT (u : ℝ) : HasDerivAt T (s u + δ) u := by
    have hs : Continuous s := M.continuous_curve_speed hc
    have hI := intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 u)
      (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt
    have hd := (hI.const_add a).add ((hasDerivAt_id' u).const_mul δ)
    rw [mul_one] at hd
    exact hd
  have h0 : T 0 = a := by simp [T]
  have h1 : T 1 = b := by
    change (a + M.length γ) + (b - a - M.length γ) * 1 = b
    ring
  let p := fun u => (T u, γ u)
  have cp : Continuous p := (continuous_iff_continuousAt.mpr
    fun u => (hT u).continuousAt).prodMk hc.continuous
  have hinit : (F ∘ p) 0 ≤ 0 := by simpa only [Function.comp_apply, p, h0] using ha
  suffices (F ∘ p) 1 < 0 by simpa only [Function.comp_apply, p, h1] using this
  apply neg_of_nonpos_of_neg_deriv_at_zeros (h.1.comp cp) hinit
  intro u _ hu
  obtain ⟨L, hL, hneg⟩ := h.2 (T u) (γ u) hu
  have hp : HasDerivAt p (s u + δ, deriv γ u) u :=
    (hT u).prodMk (hc.differentiable one_ne_zero u).hasDerivAt
  exact ⟨_, hneg (deriv γ u) _ (lt_add_of_pos_right _ hδ), hL.comp_hasDerivAt u hp⟩

theorem barrier_broken {F : ℝ × Vec n → ℝ} (h : M.Barrier F)
    {c : Vec n → Vec n → Vec n → Vec n} {x y : M.Point} {r a b : ℝ}
    (p : Broken (M.atlas c) x y r) (ha : F (a, x.coord) ≤ 0)
    (hb : r < b - a) : F (b, y.coord) < 0 := by
  induction p generalizing a b with
  | trivial =>
    refine M.barrier_curve h (γ := fun _ => x.coord) contDiff_const ha ?_
    simpa only [length, deriv_const', speed_zero, intervalIntegral.integral_zero] using hb
  | @step y z r s _ harc ih =>
    obtain ⟨γ, hc, rfl, rfl, rfl⟩ := (M.arc_iff c _ _ _).mp harc
    obtain ⟨t, ht, ht'⟩ := exists_between (show a + r < b - M.length γ by linarith only [hb])
    have hmid := ih (b := t) ha (by linarith only [ht])
    exact M.barrier_curve h hc hmid.le (by linarith only [ht'])

/-- The two endpoints need only obey opposite weak sign conditions. -/
theorem barrier_dist {F : ℝ × Vec n → ℝ} (h : M.Barrier F)
    {x y : Vec n} {a b : ℝ} (ha : F (a, x) ≤ 0) (hb : 0 ≤ F (b, y)) :
    b - a ≤ dist (M.point x) (M.point y) := by
  apply M.le_rawDist
  intro r hr
  exact le_of_not_gt fun ht => hb.not_gt (M.barrier_broken h hr ha ht)

/-- Unit upper speed and a barrier through the line force exact distances. -/
theorem barrier_isometry (γ : ℝ → Vec n) (hc : ContDiff ℝ 1 γ)
    (hu : ∀ t, M.g (γ t) (deriv γ t) (deriv γ t) ≤ 1)
    (F : ℝ × Vec n → ℝ) (h : M.Barrier F) (hzero : ∀ t, F (t, γ t) = 0) :
    Isometry (fun t => M.point (γ t)) := by
  apply isometry_iff_dist_eq.mpr
  intro s t
  rw [Real.dist_eq]
  refine le_antisymm (M.unit_upper γ hc hu s t) (abs_le.mpr ⟨?_, ?_⟩)
  · linarith only [M.barrier_dist h (hzero s).le (hzero t).ge]
  · rw [dist_comm]
    exact M.barrier_dist h (hzero t).le (hzero s).ge

end Lengths.ChartMetric
end
