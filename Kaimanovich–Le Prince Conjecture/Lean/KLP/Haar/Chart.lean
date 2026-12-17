import KLP.Haar.Z

/-! A uniform injectivity neighborhood of the rotations and a normalized P bump. -/

open Set MeasureTheory Topology
open scoped ENNReal QuotientGroup KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} (Γ : Subgroup (G d)) [DiscreteTopology Γ]

theorem exists_rotation_section (hΓ : ∀ g ∈ Γ, Rotation g → g = 1) :
    ∃ U : Set (positive d), IsOpen U ∧ 1 ∈ U ∧ InjOn (invProj Γ) (pPart ⁻¹' U) := by
  obtain ⟨O, hO, hOΓ⟩ : ∃ O : Set (G d), IsOpen O ∧ O ∩ (Γ : Set (G d)) = {1} :=
    discreteTopology_subtype_iff'.mp (inferInstance : DiscreteTopology Γ) 1 Γ.one_mem
  have h1 : (1 : G d) ∈ O :=
    (show (1 : G d) ∈ O ∩ (Γ : Set (G d)) from hOΓ.symm ▸ mem_singleton _).1
  let W := O ∪ (Γ : Set (G d))ᶜ
  have hW : IsOpen W := hO.union Subgroup.isClosed_of_discreteTopology.isOpen_compl
  have hK : (rotations d : Set (G d)) ⊆ W := by
    intro g hg
    by_cases h : g ∈ Γ
    · exact Or.inl ((hΓ g h hg).symm ▸ h1)
    exact Or.inr h
  let S := {z : G d × G d | z.1 * z.2⁻¹ ∈ W}
  have hS : IsOpen S := hW.preimage (continuous_fst.mul continuous_snd.inv)
  have hKS : (rotations d : Set (G d)) ×ˢ (rotations d : Set (G d)) ⊆ S :=
    fun _ h => hK ((rotations d).mul_mem h.1 ((rotations d).inv_mem h.2))
  obtain ⟨A, B, hA, hB, hKA, hKB, hAB⟩ :=
    generalized_tube_lemma (rotations_compact d) (rotations_compact d) hS hKS
  have hinj : InjOn (invProj Γ) (A ∩ B) := by
    intro x hx y hy he
    have hxy := invProj_eq.mp he
    have hw := hAB (show (x, y) ∈ A ×ˢ B from ⟨hx.1, hy.2⟩)
    change x * y⁻¹ ∈ O ∨ x * y⁻¹ ∉ Γ at hw
    have ho : x * y⁻¹ ∈ O ∩ (Γ : Set (G d)) := ⟨hw.resolve_right (fun h => h hxy), hxy⟩
    rw [hOΓ, mem_singleton_iff, mul_inv_eq_one] at ho
    exact ho
  have h0 : (univ : Set (rotations d)) ×ˢ ({1} : Set (positive d)) ⊆
      coordinates d ⁻¹' (A ∩ B) := by
    rintro ⟨k, p⟩ ⟨_, hp⟩
    change p = 1 at hp
    change k.val * p.val ∈ A ∩ B
    rw [hp, Subgroup.coe_one, mul_one]
    exact ⟨hKA k.property, hKB k.property⟩
  obtain ⟨V, U, _, hU, hV, h1U, hVU⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton ((hA.inter hB).preimage (coordinates d).continuous) h0
  refine ⟨U, hU, h1U (mem_singleton _), hinj.mono ?_⟩
  intro g hg
  have he := hVU (show (kPart g, pPart g) ∈ V ×ˢ U from ⟨hV (mem_univ _), hg⟩)
  change (kPart g).val * (pPart g).val ∈ A ∩ B at he
  rwa [factor] at he

theorem compact_pPart_preimage {U : Set (positive d)} (hU : IsCompact U) :
    IsCompact (pPart ⁻¹' U) := by
  have he : pPart ⁻¹' U = coordinates d '' (univ ×ˢ U) := by
    ext g
    rw [Homeomorph.image_eq_preimage_symm]
    change pPart g ∈ U ↔ kPart g ∈ univ ∧ pPart g ∈ U
    simp
  rw [he]
  exact (isCompact_univ.prod hU).image (coordinates d).continuous

theorem exists_normalized_bump {U : Set (positive d)} (hU : IsOpen U) (hu : 1 ∈ U)
    {c : ℝ} (hc : 0 < c) :
    ∃ χ : positive d → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ p, 0 ≤ χ p) ∧ (∫ p, χ p ∂rightP d) = c := by
  obtain ⟨f, hf, hk, hs, hr⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hU
      (singleton_subset_iff.mpr hu)
  have h1 : f 1 ≠ 0 := (show f 1 = 1 from hf (mem_singleton _)).trans_ne one_ne_zero
  have hp : 0 < ∫ p, f p ∂rightP d :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk (fun x => (hr x).1) h1
  let r := c / ∫ p, f p ∂rightP d
  refine ⟨fun p => r * f p, continuous_const.mul f.continuous, ?_, ?_, fun p =>
    mul_nonneg (div_pos hc hp).le (hr p).1, ?_⟩
  · exact hk.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
  · exact tsupport_mul_subset_right.trans hs
  · unfold r
    rw [integral_const_mul, div_mul_cancel₀ _ hp.ne']

end KLP.Haar
