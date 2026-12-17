import Mathlib.Analysis.Calculus.MeanValue
import Lengths.TubeBump

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Set
namespace Lengths.Hyp.Tube
open scoped Lengths.Curv.Cached
open Lengths.Curv (pullback jet)

/-! The double mean-value estimate and the universal cost of localization. -/

theorem small_from_anchor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → E} {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hg : ∀ y : V, ‖y‖ ≤ 2*r → ContDiffAt ℝ ∞ g y)
    (hdd : ∀ y : V, ‖y‖ ≤ 2*r → ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ η)
    {z : V} (hz : ‖z‖ ≤ 2*r) (h₀ : g z = 0) (h₁ : fderiv ℝ g z = 0) :
    Bounds g 0 (8*η*r^2) (4*η*r) η := by
  let s := Metric.closedBall (0 : V) (2*r)
  have hm {x : V} : x ∈ s ↔ ‖x‖ ≤ 2*r := by
    unfold s
    rw [Metric.mem_closedBall, dist_zero_right]
  have hh : (0 : V) ∈ s := hm.mpr (by rw [norm_zero]; positivity)
  have hs : Convex ℝ s := convex_closedBall _ _
  have hz' := hm.mpr hz
  have hd : ∀ y ∈ s, DifferentiableAt ℝ (fderiv ℝ g) y := fun y hy =>
    Curv.diffAt_of_smooth (Curv.smoothAt_deriv (hg y (hm.mp hy)))
  have hd' : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ η := fun y hy => hdd y (hm.mp hy)
  have hD : ∀ y ∈ s, ‖fderiv ℝ g y‖ ≤ 4*η*r := by
    intro y hy
    have h := hs.norm_image_sub_le_of_norm_fderiv_le hd hd' hz' hy
    rw [h₁, sub_zero] at h
    have hb : ‖y - z‖ ≤ 4*r := (norm_sub_le y z).trans (by linarith [hm.mp hy])
    exact h.trans ((mul_le_mul_of_nonneg_left hb hη.le).trans (by linarith))
  refine ⟨hg _ (hm.mp hh), ?_, hD _ hh, hdd _ (hm.mp hh)⟩
  have d : ∀ y ∈ s, DifferentiableAt ℝ g y :=
    fun y hy => Curv.diffAt_of_smooth (hg y (hm.mp hy))
  have h := hs.norm_image_sub_le_of_norm_fderiv_le d hD hz' hh
  rw [h₀, sub_zero, zero_sub, norm_neg] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4*η*r)).trans (by
    apply le_of_eq
    ring))

private theorem cost {K η r : ℝ} (hk : 0 < K) (he : 0 < η) (hr : 0 < r) (hs : r ≤ 1) :
    K * (8 * η * r^2) ≤ 121*K*η ∧
    K * (4*η*r) + K * (3/r) * (8*η*r^2) ≤ 121*K*η ∧
    (K*η + K * (3/r) * (4*η*r)) +
      (K * (3/r) * (4*η*r) + (K*(3/r) + K*(3/r)*(3/r)) * (8*η*r^2)) ≤ 121*K*η := by
  have h₁ : K * (4*η*r) + K * (3/r) * (8*η*r^2) = 28*K*η*r := by
    field_simp
    ring
  have h₂ : (K*η + K * (3/r) * (4*η*r)) +
      (K * (3/r) * (4*η*r) + (K*(3/r) + K*(3/r)*(3/r)) * (8*η*r^2)) =
      97*K*η + 24*K*η*r := by
    field_simp
    ring
  have ht := mul_pos hk he
  have hu := mul_le_mul_of_nonneg_left hs ht.le
  have hv := mul_le_mul_of_nonneg_left (show r ^ 2 ≤ 1 by nlinarith) ht.le
  rw [h₁, h₂]
  constructor
  · linarith
  · constructor <;> linarith

theorem cutoff_estimate {g : Curv.Field} {Q : V → V} {K η r : ℝ}
    (hk : 0 < K) (hc : Controls K) (he : 0 < η) (hr : 0 < r) (hs : r ≤ 1)
    (hQ : ContDiffAt ℝ ∞ Q 0) (h₀ : ‖Q 0‖ ≤ r)
    (h₁ : ‖fderiv ℝ Q 0‖ ≤ 3) (h₂ : ‖fderiv ℝ (fderiv ℝ Q) 0‖ ≤ 3)
    (hg : ∀ y : V, ‖y‖ ≤ 2*r → ContDiffAt ℝ ∞ g y)
    (hdd : ∀ y : V, ‖y‖ ≤ 2*r → ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ η)
    {z : V} (hz : ‖z‖ ≤ 2*r) (hval : g z = 0) (hder : fderiv ℝ g z = 0) :
    ‖jet (fun y => bump (r⁻¹ • Q y) • g y) 0‖ ≤ 121*K*η := by
  have hb := small_from_anchor he hr hg hdd hz hval hder
  have hh := (scaled_bump hc hr hQ h₀ h₁ h₂).smul hb
  obtain ⟨ha,hb',hd⟩ := cost hk he hr hs
  rw [jet, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  exact ⟨hh.value.trans ha, hh.first.trans hb', hh.second.trans hd⟩

end Lengths.Hyp.Tube

