import Lengths.CalibRay
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Global convexity along rays of a centered hyperplane

L is the time derivative pairing with the moving normal. Along a unit
hyperbolic ray L'' = L, and L ≤ -1/2. The dual energy E has E'' < 1/2
by re-centering at each point. Thus L² − E is convex everywhere.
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

theorem convex_comparison {L E : ℝ → ℝ}
    (hdL : Differentiable ℝ L) (hdE : Differentiable ℝ E)
    (hL : ∀ s, HasDerivAt (deriv L) (L s) s)
    (hE : ∀ s, ∃ r, r < 1/2 ∧ HasDerivAt (deriv E) r s)
    (hbound : ∀ s, L s ≤ -(1/2))
    (hL0 : L 0 = -1) (hE0 : E 0 = 1) (he : deriv E 0 = -(2 * deriv L 0))
    {s : ℝ} (hs : 0 ≤ s) : E s ≤ (L s)^2 := by
  let Q := fun u => L u * L u - E u
  let D := fun u => deriv L u * L u + L u * deriv L u - deriv E u
  have d (u : ℝ) : HasDerivAt Q (D u) u :=
    ((hdL u).hasDerivAt.mul (hdL u).hasDerivAt).sub (hdE u).hasDerivAt
  have d2 (u : ℝ) : ∃ v, 0 ≤ v ∧ HasDerivAt D v u := by
    obtain ⟨r, hr, h⟩ := hE u
    have h' := (hdL u).hasDerivAt
    refine ⟨_, ?_, (((hL u).mul h').add (h'.mul (hL u))).sub h⟩
    nlinarith only [hr, hbound u, sq_nonneg (deriv L u)]
  have hm : Monotone D := by
    refine monotone_of_deriv_nonneg ?_ ?_
    · intro u
      obtain ⟨v, -, hv⟩ := d2 u
      exact hv.differentiableAt
    · intro u
      obtain ⟨v, hp, hv⟩ := d2 u
      rwa [hv.deriv]
  have D0 : D 0 = 0 := by unfold D; rw [hL0, he]; ring
  have hdQ : Differentiable ℝ Q := fun u => (d u).differentiableAt
  have hmQ : MonotoneOn Q (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hdQ.continuous.continuousOn
      hdQ.differentiableOn ?_
    intro u hu
    rw [(d u).deriv]
    exact D0 ▸ hm (show 0 ≤ u from interior_subset hu)
  have hh := hmQ (Set.mem_Ici.mpr le_rfl) hs hs
  unfold Q at hh
  rw [hL0, hE0] at hh
  linarith only [hh]

def pairing (w b : V) (s : ℝ) : ℝ := sinh s * (w ⬝ᵥ b) - cosh s

theorem pairing_deriv (w b : V) (s : ℝ) :
    HasDerivAt (pairing w b) (cosh s * (w ⬝ᵥ b) - sinh s) s :=
  ((Real.hasDerivAt_sinh s).mul_const _).sub (Real.hasDerivAt_cosh s)

theorem pairing_second (w b : V) (s : ℝ) :
    HasDerivAt (deriv (pairing w b)) (pairing w b s) s := by
  have he : deriv (pairing w b) = fun u => cosh u * (w ⬝ᵥ b) - sinh u :=
    funext fun u => (pairing_deriv w b u).deriv
  rw [he]
  exact ((Real.hasDerivAt_cosh s).mul_const _).sub (Real.hasDerivAt_sinh s)

variable {g : Curv.Field} {w n b : V}

theorem pairing_eq (hw : w ⬝ᵥ w = 1) (b : V) (s : ℝ) :
    pairing w b s = lor (pt (ray w s)) (1,b) := by
  simp only [lor, pt_snd, pt_fst, ray_time hw, mul_one]
  simp only [pairing, ray, smul_dotProduct,
    smul_eq_mul]

theorem Center.ray_bound (h : Center g n b) (hg : SmoothMetric g) (hj : Close g)
    (hw : w ⬝ᵥ w = 1) (hn : w ⬝ᵥ n = 0) {s : ℝ} (hs : 0 ≤ s) :
    energy (g ∘ ray w) (dotL n) s ≤ (pairing w b s)^2 := by
  refine convex_comparison (fun u => (pairing_deriv w b u).differentiableAt)
    (fun u => energy_diffAt (diffAt_of_smooth (hg.smooth.comp (ray_smooth w)).contDiffAt)
      (hg.pos _).invertible _) (pairing_second w b) ?_ ?_ ?_
    (h.energy_zero hg (ray_zero w)) ?_ hs
  · intro u
    exact ⟨_, (hj (axial hw u)).2.2 (w,n) ⟨hw, h.norm_le hj, hn⟩, ray_energy_second hg hw hn u⟩
  · intro u
    rw [pairing_eq hw]
    exact h.deriv_bound hj _
  · simp [pairing]
  · rw [(pairing_deriv _ _ _).deriv]
    simpa using h.energy_deriv_zero hg (ray_smooth w) (ray_zero w) (ray_vel w)

theorem Center.hyperplane_bound (h : Center g n b) (hg : SmoothMetric g) (hj : Close g)
    {x : V} (hn : x ⬝ᵥ n = 0) :
    dotL n ((g x).inverse (dotL n)) ≤ (lor (pt x) (1,b))^2 := by
  by_cases hx : x = 0
  · have e := h.energy_zero hg (ray_zero (0 : V))
    simp only [energy, dual, Function.comp_apply, ray_zero] at e
    rw [hx, e, lor_o]
    norm_num
  obtain ⟨w, s, hw, hp, hs, rfl⟩ := exists_ray hx hn
  rw [← pairing_eq hw]
  exact h.ray_bound hg hj hw hp hs

theorem metric_nonneg (hg : SmoothMetric g) (x v : V) : 0 ≤ g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (hg.pos x v hv).le

theorem metric_cs (hg : SmoothMetric g) (x u v : V) :
    (g x u v)^2 ≤ g x u u * g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  have hp := hg.pos x v hv
  have h := metric_nonneg hg x (g x v v • u - g x u v • v)
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hg.symm x v u] at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

theorem dual_cs (hg : SmoothMetric g) (x : V) (a : Cov) (v : V) :
    (a v)^2 ≤ a ((g x).inverse a) * g x v v := by
  have h := metric_cs hg x ((g x).inverse a) v
  rwa [(hg.pos x).invertible.self_apply_inverse] at h

theorem Center.barrier (h : Center g n b) (hg : SmoothMetric g) (hj : Close g)
    {x : V} (hn : lor (pt x) (0,n) = 0) (v : V) :
    lor (tan x v) (0,n) ≤ -lor (pt x) (1,b) * Real.sqrt (g x v v) := by
  have hp : 0 ≤ -lor (pt x) (1,b) := by linarith only [h.deriv_bound hj x]
  rw [lor_spatial]
  apply le_of_sq_le_sq _ (mul_nonneg hp (Real.sqrt_nonneg _))
  rw [mul_pow, neg_sq, Real.sq_sqrt (metric_nonneg hg x v)]
  have hn' : x ⬝ᵥ n = 0 := by simpa [lor] using hn
  exact (dual_cs hg x (dotL n) v).trans
    (mul_le_mul_of_nonneg_right (h.hyperplane_bound hg hj hn') (metric_nonneg hg x v))

end Lengths.Calib
