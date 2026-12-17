import KLP.Kernel.Radius
import KLP.Haar.Cutoffs

/-! A choice of the normalized quotient and rotation cutoffs with quantitative
regularity on every compact set of representatives. -/

open KLP.Haar Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]

structure RegularCutoffs (C : Cutoffs Γ) : Prop where
  χ : FlatLip (fun x => C.χ (pPart x))
  ξ : FlatLip C.ξ

theorem regular_period_one :
    ∃ ρ : G 7 → ℝ, FlatLip ρ ∧ HasCompactSupport ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ ∀ z, period Γ ρ z = 1 := by
  obtain ⟨B,_,hb⟩ := compact_bound (domain Γ).compact continuous_flat
  let f := fun x => max 0 (B + 1 - size x)
  have hf : FlatLip f := ((flatLip_const _).sub flatLip_size).posPart
  have hK : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (compact_size (B+1)) ?_
    intro x hx
    change size x ≤ B + 1
    by_contra! he
    exact hx (max_eq_left (sub_nonpos.mpr he.le))
  have hp (z : Z Γ) : 1 ≤ period Γ f z := by
    obtain ⟨x,rfl⟩ := invProj_surjective Γ z
    obtain ⟨γ,hγ,_⟩ := (domain Γ).reps x
    have h1 : size (γ • x) ≤ B := hb _ ((domain Γ).sub hγ)
    have h2 : 1 ≤ f (γ • x) := le_max_of_le_right (by linarith)
    have he := le_period Γ hK (fun x => le_max_left _ _) (γ • x)
    rw [invProj_smul] at he
    exact h2.trans he
  let b := fun z => (period Γ f z)⁻¹
  have hb' : FlatLip (fun x => b (invProj Γ x)) :=
    (hf.lift_period Γ hK).inv_ge_one (fun x => hp _)
  refine ⟨fun x => f x * b (invProj Γ x), hf.mul hb', ?_, fun x =>
    mul_nonneg (le_max_left _ _) (inv_nonneg.mpr (zero_le_one.trans (hp _))), fun z => ?_⟩
  · exact hK.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
  rw [period_mul_right]
  exact mul_inv_cancel₀ (zero_lt_one.trans_le (hp z)).ne'

theorem regular_section {K U : Set (G 7)} (hKU : K ⊆ U) (hi : InjOn (invProj Γ) U)
    {f : G 7 → ℝ} (hf : FlatLip f) (hk : HasCompactSupport f)
    (hs : Function.support f ⊆ U) (hr : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (he : ∀ x ∈ K, f x = 1) :
    ∃ ξ : G 7 → ℝ, FlatLip ξ ∧ HasCompactSupport ξ ∧ (∀ x, 0 ≤ ξ x) ∧
      (∀ z, period Γ ξ z = 1) ∧ ∀ x ∈ K, ∀ y, invProj Γ y = invProj Γ x →
        (x = y → ξ y = 1) ∧ (x ≠ y → ξ y = 0) := by
  obtain ⟨ρ,hρ,kρ,pρ,eρ⟩ := regular_period_one Γ
  let b (z : Z Γ) := 1 - period Γ f z
  have hb : FlatLip (fun x => b (invProj Γ x)) :=
    (flatLip_const _).sub (hf.lift_period Γ hk)
  have hp (z : Z Γ) : 0 ≤ b z := by
    apply sub_nonneg.mpr
    by_cases h : ∃ x, invProj Γ x = z ∧ f x ≠ 0
    · obtain ⟨x,rfl,hx⟩ := h
      rw [period_of_section Γ hi hs (hs hx)]
      exact (hr x).2
    · push Not at h
      rw [period_eq_zero Γ h]
      exact zero_le_one
  have hc : HasCompactSupport (fun x => ρ x * b (invProj Γ x)) :=
    IsCompact.of_isClosed_subset kρ (isClosed_tsupport _) tsupport_mul_subset_left
  refine ⟨fun x => f x + ρ x * b (invProj Γ x), hf.add (hρ.mul hb), HasCompactSupport.add hk hc,
    fun x => add_nonneg (hr x).1 (mul_nonneg (pρ x) (hp _)), fun z => ?_, ?_⟩
  · rw [period_add Γ hk hc, period_mul_right, eρ, one_mul, add_comm]
    exact sub_add_cancel _ _
  intro x hx y hy
  have hx1 := he x hx
  have hb0 : b (invProj Γ y) = 0 := by
    unfold b
    rw [hy, period_of_section Γ hi hs (hKU hx), hx1, sub_self]
  dsimp only
  rw [hb0, mul_zero, add_zero]
  refine ⟨fun h => h ▸ hx1, fun hne => ?_⟩
  by_contra hn
  exact hne (hi (hKU hx) (hs hn) hy.symm)

private theorem normalized_radial {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : positive 7 → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
      (∀ p ∈ tsupport χ, radius p.val ≤ ε) ∧ (∀ p, 0 ≤ χ p) ∧
      (∫ p, χ p ∂rightP 7) = covol Γ ∧ FlatLip (fun x => χ (pPart x)) := by
  let f := fun p : positive 7 => radial ε 0 p.val
  have hf : Continuous f := (radial_lip hε 0).cont.comp continuous_subtype_val
  have hs : tsupport f ⊆ {p | radius p.val ≤ ε} := by
    refine closure_minimal (fun p hp => ?_)
      (isClosed_le (radius_lip.cont.comp continuous_subtype_val) continuous_const)
    change radius p.val ≤ ε
    simpa only [zero_add, one_mul] using radial_support hε
      (show radial ε 0 p.val ≠ 0 from hp)
  have hk := (radius_compactP ε).of_isClosed_subset (isClosed_tsupport _) hs
  have h1 : f 1 ≠ 0 := by simp [f, radial, mask]
  have hp : 0 < ∫ p, f p ∂rightP 7 :=
    hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk (fun _ => mask_nonneg _ _) h1
  let a := covol Γ / ∫ p, f p ∂rightP 7
  refine ⟨fun p => a * f p, continuous_const.mul hf, ?_, ?_, fun p =>
    mul_nonneg (div_pos (covol_pos Γ) hp).le (mask_nonneg _ _), ?_, ?_⟩
  · exact hk.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
  · exact fun p h => hs (tsupport_mul_subset_right h)
  · unfold a
    rw [integral_const_mul, div_mul_cancel₀ _ hp.ne']
  have he (x : G 7) : f (pPart x) = radial ε 0 x := by simp only [f, radial, radius_pPart]
  simp only [he]
  exact (flatLip_const a).mul (radial_lip hε 0)

theorem exists_regular_cutoffs (hΓ : ∀ g ∈ Γ, Rotation g → g = 1) :
    ∃ C : Cutoffs Γ, RegularCutoffs Γ C := by
  obtain ⟨U,hU,h1,hi⟩ := exists_rotation_section Γ hΓ
  obtain ⟨ε,hε,hs⟩ := small_radius hU h1
  obtain ⟨χ,hχ,kχ,sχ,pχ,eχ,lχ⟩ := normalized_radial Γ hε
  have hs' : tsupport χ ⊆ U := fun p hp => hs p (by linarith [sχ p hp])
  have hsu : Function.support (radial ε 1) ⊆ pPart ⁻¹' U := by
    intro x hx
    apply hs
    rw [radius_pPart]
    simpa only [one_add_one_eq_two] using radial_support hε
      (show radial ε 1 x ≠ 0 from hx)
  have he (x : G 7) (hx : x ∈ pPart ⁻¹' tsupport χ) : radial ε 1 x = 1 := by
    have h := sχ (pPart x) hx
    rw [radius_pPart] at h
    exact mask_one ((div_le_iff₀ hε).mpr (by simpa using h))
  obtain ⟨ξ,hξ,kξ,pξ,eξ,ht⟩ := regular_section Γ (preimage_mono hs') hi
    (radial_lip hε 1) (radial_compact hε 1) hsu
    (fun x => ⟨mask_nonneg _ _,mask_le_one _ _⟩) he
  exact ⟨⟨U,hU,h1,hi,χ,hχ,kχ,hs',pχ,eχ,ξ,hξ.cont,kξ,pξ,eξ,ht⟩,lχ,hξ⟩

end KLP.Kernel
