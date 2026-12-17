import KLP.Haar.Chart
import KLP.Haar.PeriodLemmas

/-! A compactly supported period-one cutoff selecting the embedded rotation chart. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]

theorem exists_section_cutoff {K U : Set (G d)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hi : InjOn (invProj Γ) U) :
    ∃ ξ : G d → ℝ, Continuous ξ ∧ HasCompactSupport ξ ∧ (∀ x, 0 ≤ ξ x) ∧
      (∀ z, period Γ ξ z = 1) ∧ ∀ x ∈ K, ∀ y, invProj Γ y = invProj Γ x →
        (x = y → ξ y = 1) ∧ (x ≠ y → ξ y = 0) := by
  obtain ⟨ρ, hρ, kρ, pρ, eρ⟩ := exists_period_one Γ
  obtain ⟨f, hf, hk, hs, hr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  have hsu : Function.support f ⊆ U := subset_closure.trans hs
  let b (z : Z Γ) := 1 - period Γ f z
  have hb : Continuous b := continuous_const.sub (continuous_period Γ f.continuous hk)
  have hp (z : Z Γ) : 0 ≤ b z := by
    apply sub_nonneg.mpr
    by_cases h : ∃ x, invProj Γ x = z ∧ f x ≠ 0
    · obtain ⟨x, rfl, hx⟩ := h
      rw [period_of_section Γ hi hsu (hsu hx)]
      exact (hr x).2
    · push Not at h
      rw [period_eq_zero Γ h]
      exact zero_le_one
  have hc : HasCompactSupport (fun x => ρ x * b (invProj Γ x)) :=
    IsCompact.of_isClosed_subset kρ (isClosed_tsupport _) tsupport_mul_subset_left
  refine ⟨fun x => f x + ρ x * b (invProj Γ x),
    f.continuous.add (hρ.mul (hb.comp (continuous_invProj Γ))), HasCompactSupport.add hk hc,
    fun x => add_nonneg (hr x).1 (mul_nonneg (pρ x) (hp _)), fun z => ?_, ?_⟩
  · rw [period_add Γ hk hc, period_mul_right, eρ, one_mul]
    rw [add_comm]
    exact sub_add_cancel _ _
  · intro x hx y hy
    have hx1 : f x = 1 := hf hx
    have hb0 : b (invProj Γ y) = 0 := by
      unfold b
      rw [hy, period_of_section Γ hi hsu (hKU hx), hx1, sub_self]
    dsimp only
    rw [hb0, mul_zero, add_zero]
    refine ⟨fun he => he ▸ hx1, fun hne => ?_⟩
    by_contra hn
    exact hne (hi (hKU hx) (hsu hn) hy.symm)

structure Cutoffs (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (Z Γ)] where
  U : Set (positive d)
  open_U : IsOpen U
  one_mem : (1 : positive d) ∈ U
  section_inj : InjOn (invProj Γ) (pPart ⁻¹' U)
  χ : positive d → ℝ
  continuous_χ : Continuous χ
  compact_χ : HasCompactSupport χ
  support_χ : tsupport χ ⊆ U
  nonneg_χ : ∀ p, 0 ≤ χ p
  integral_χ : (∫ p, χ p ∂rightP d) = covol Γ
  ξ : G d → ℝ
  continuous_ξ : Continuous ξ
  compact_ξ : HasCompactSupport ξ
  nonneg_ξ : ∀ x, 0 ≤ ξ x
  period_ξ : ∀ z, period Γ ξ z = 1
  select : ∀ x, pPart x ∈ tsupport χ → ∀ y, invProj Γ y = invProj Γ x →
    (x = y → ξ y = 1) ∧ (x ≠ y → ξ y = 0)

theorem exists_cutoffs (hΓ : ∀ g ∈ Γ, Rotation g → g = 1) : Nonempty (Cutoffs Γ) := by
  obtain ⟨U, hu, h1, hi⟩ := exists_rotation_section Γ hΓ
  obtain ⟨χ, hc, hk, hs, hp, he⟩ := exists_normalized_bump hu h1 (covol_pos Γ)
  obtain ⟨ξ, hξ, kξ, pξ, eξ, ht⟩ := exists_section_cutoff Γ (compact_pPart_preimage hk)
    (hu.preimage (continuous_pPart d)) (preimage_mono hs) hi
  exact ⟨⟨U, hu, h1, hi, χ, hc, hk, hs, hp, he, ξ, hξ, kξ, pξ, eξ, ht⟩⟩

end KLP.Haar
