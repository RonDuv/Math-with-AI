import KLP.Kernel.Source
import KLP.Kernel.ZBound

/-! The base vector and the return functional have uniform bounded
representatives with controlled first differences. -/

open KLP.Haar KLP.Shell MeasureTheory Set
open scoped KLP.Haar.Borel ComplexConjugate ComplexInnerProductSpace

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {A D : ℝ} {τ : positive 7 →* ℂ} {C : Cutoffs Γ}

theorem twist_bounds (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {f : G 7 → ℝ} (hf : FlatLip f) (hc : HasCompactSupport f) (ha : 0 ≤ A) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ σ : G 7 → ℂ, (∀ x, ‖σ x‖ = 1) →
      (∀ x y, ‖σ y - σ x‖ ≤ A * ‖weight (pPart y) - weight (pPart x)‖) →
      ZBound U (period Γ (fun x => σ x * (f x : ℂ))) := by
  obtain ⟨r⟩ := Reps.exists_reps Γ hc
  obtain ⟨B,hB,hb⟩ := flatLip_pairs hf r.compact
  obtain ⟨Q,hQ,hq⟩ := lip_weight.lip r.compact
  let D := max 1 (A * Q)
  have hD : 1 ≤ D := le_max_left _ _
  have hR := r.pos
  refine ⟨r.s.card * (2 * D * B * r.B), by positivity, fun σ hσ hs => ?_⟩
  refine r.period_bound ?_ (by positivity) ?_
  · intro x hx
    exact subset_tsupport _ fun he => hx (by simp [he])
  intro x hx y hy
  refine PairEst.mul_right ?_ (hb x hx y hy)
  constructor
  · rw [hσ,mul_one]; exact hD
  · rw [hσ,mul_one]; exact hD
  rw [mul_one]
  exact (hs x y).trans ((mul_le_mul_of_nonneg_left (hq y hy x hx) ha).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

structure PacketBounds (C : Cutoffs Γ) (τ : positive 7 →* ℂ) (D : ℝ) : Prop where
  one_le : 1 ≤ D
  base : ZBound D (C.base τ)
  dual : ZBound D (C.returnWeight τ)

theorem exists_packet_bounds (hC : RegularCutoffs Γ C) (ha : 0 ≤ A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {τ : positive 7 →* ℂ}, UnitPhase τ A → PacketBounds C τ D := by
  have hk : HasCompactSupport (fun x => C.χ (pPart x)) := by
    refine HasCompactSupport.of_support_subset_isCompact (compact_pPart_preimage C.compact_χ) ?_
    exact fun x hx => subset_tsupport _ hx
  obtain ⟨B,hB,hb⟩ := twist_bounds Γ hC.χ hk ha
  obtain ⟨Q,hQ,hq⟩ := twist_bounds Γ hC.ξ C.compact_ξ ha
  let D := max 1 (max B Q)
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨D,hd,fun {τ} hτ => ⟨hd, ?_, ?_⟩⟩
  · have he : C.liftTerm τ 1 = fun x => τ ((pPart x)⁻¹) * (C.χ (pPart x) : ℂ) := by
      funext x
      rw [Cutoffs.liftTerm, Pi.one_apply, mul_one, mul_comm]
    rw [Cutoffs.base, Cutoffs.J, he]
    refine (hb (fun x => τ ((pPart x)⁻¹)) (fun _ => hτ.unit _) ?_).mono
      ((le_max_left B Q).trans (le_max_right _ _))
    intro x y
    have h := hτ.lip ((pPart y)⁻¹) ((pPart x)⁻¹)
    rwa [weight_inv, weight_inv, neg_sub_neg, norm_sub_rev (weight (pPart x))] at h
  exact (hq (fun x => τ (pPart x)) (fun _ => hτ.unit _) (fun x y => hτ.lip _ _)).mono
    ((le_max_right B Q).trans (le_max_right _ _))

namespace PacketBounds

variable (H : PacketBounds C τ D) (hτ : Continuous τ)
include H

theorem pos : 0 < D := zero_lt_one.trans_le H.one_le

theorem base_norm (hτ : Continuous τ) : ‖C.baseVec hτ‖ ≤ D :=
  ZBound.L2_le (f := ⟨_, C.continuous_base hτ⟩) H.base

theorem base_lip (hτ : Continuous τ) (g : G 7) (hg : inc g ≤ 1) :
    ‖C.baseVec hτ - translate Γ g (C.baseVec hτ)‖ ≤ D * inc g :=
  ZBound.L2_lip (f := ⟨_, C.continuous_base hτ⟩) H.base _ hg

theorem dual_norm (hτ : Continuous τ) : ‖C.dualVec hτ‖ ≤ D :=
  ZBound.L2_le (f := ⟨_, Complex.continuous_conj.comp (C.continuous_returnWeight hτ)⟩)
    H.dual.conjugate

theorem dual_lip (hτ : Continuous τ) (g : G 7) (hg : inc g ≤ 1) :
    ‖C.dualVec hτ - translate Γ g (C.dualVec hτ)‖ ≤ D * inc g :=
  ZBound.L2_lip (f := ⟨_, Complex.continuous_conj.comp (C.continuous_returnWeight hτ)⟩)
    H.dual.conjugate _ hg

theorem ell_le (hτ : Continuous τ) (f : ZL2 Γ) :
    ‖C.ellCLM hτ f‖ ≤ D * ‖f‖ :=
  (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_right (H.dual_norm hτ) (norm_nonneg _))

theorem ell_norm (hτ : Continuous τ) : ‖C.ellCLM hτ‖ ≤ D :=
  (C.ellCLM hτ).opNorm_le_bound H.pos.le (H.ell_le hτ)

end PacketBounds
end KLP.Kernel
