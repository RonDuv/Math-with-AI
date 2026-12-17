import KLP.Haar.Z

/-! The locally finite sum over representatives and its exact integral. -/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal QuotientGroup KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} (Γ : Subgroup (G d))
variable {E : Type*} [NormedAddCommGroup E]

def reprZ (z : Z Γ) : G d := Classical.choose (invProj_surjective Γ z)

@[simp] theorem reprZ_spec (z : Z Γ) : invProj Γ (reprZ Γ z) = z :=
  Classical.choose_spec (invProj_surjective Γ z)

/-- Sum over all representatives. With compact support the sum is locally finite. -/
def period (f : G d → E) (z : Z Γ) : E := ∑' γ : Γ, f (γ • reprZ Γ z)

theorem period_invProj (f : G d → E) (x : G d) :
    period Γ f (invProj Γ x) = ∑' γ : Γ, f (γ • x) := by
  obtain ⟨γ, hγ⟩ := invProj_eq_iff.mp (reprZ_spec Γ (invProj Γ x))
  simp only [period, hγ, ← mul_smul]
  exact (Equiv.mulRight γ).tsum_eq (fun δ : Γ => f (δ • x))

variable [DiscreteTopology Γ]

theorem finite_translates {K L : Set (G d)} (hK : IsCompact K) (hL : IsCompact L) :
    {γ : Γ | ∃ x ∈ K, γ • x ∈ L}.Finite := by
  have hd : IsDiscrete (Γ : Set (G d)) := isDiscrete_iff_discreteTopology.mpr inferInstance
  have hc := ((hL.mul hK.inv).inter_right Subgroup.isClosed_of_discreteTopology).finite
    (hd.mono inter_subset_right)
  refine (hc.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨x, hx, hγ⟩
  exact ⟨⟨γ.val * x, hγ, x⁻¹, (by simpa using hx), mul_inv_cancel_right _ _⟩, γ.property⟩

theorem finite_period {K : Set (G d)} (hK : IsCompact K) {f : G d → E}
    (hc : HasCompactSupport f) :
    ∃ s : Finset Γ, ∀ x ∈ K, ∀ γ : Γ, γ ∉ s → f (γ • x) = 0 := by
  classical
  let hf := finite_translates Γ hK hc
  refine ⟨hf.toFinset, fun x hx γ hγ => ?_⟩
  by_contra hn
  exact hγ (hf.mem_toFinset.mpr ⟨x, hx, subset_closure hn⟩)

omit [DiscreteTopology Γ] in
theorem period_eq_sum {f : G d → E} {s : Finset Γ} {x : G d}
    (hs : ∀ γ : Γ, γ ∉ s → f (γ • x) = 0) :
    period Γ f (invProj Γ x) = ∑ γ ∈ s, f (γ • x) := by
  rw [period_invProj]
  exact tsum_eq_sum hs

theorem continuous_period {f : G d → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (period Γ f) := by
  rw [(invProj_quotient Γ).continuous_iff, continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨s, hs⟩ := finite_period Γ hK hc
  have hsum : Continuous (fun y : G d => ∑ γ ∈ s, f (γ • y)) :=
    continuous_finsetSum _ fun γ _ => hf.comp (continuous_const.mul continuous_id)
  refine hsum.continuousAt.congr_of_eventuallyEq ?_
  exact eventually_of_mem hx fun y hy => period_eq_sum Γ (hs y hy)

variable [CompactSpace (Z Γ)] [NormedSpace ℝ E]

theorem integral_period {f : G d → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ z, period Γ f z ∂dz Γ) = (covol Γ)⁻¹ • ∫ x, f x ∂haarG d := by
  let _ := haarG_haar Γ
  let _ := subgroup_countable Γ
  obtain ⟨s, hs⟩ := finite_period Γ (domain Γ).compact hc
  have hi : Integrable f (haarG d) := hf.integrable_of_hasCompactSupport hc
  have hsum (γ : Γ) (_ : γ ∈ s) : Integrable (fun x => f (γ • x))
      ((haarG d).restrict (domain Γ).carrier) :=
    ((hf.comp (Homeomorph.mulLeft γ.val).continuous).integrable_of_hasCompactSupport (hc.comp_homeomorph (Homeomorph.mulLeft γ.val))).restrict
  have he : (∫ x, f x ∂haarG d) =
      ∑' γ : Γ, ∫ x in (domain Γ).carrier, f (γ • x) ∂haarG d :=
    ((domain_fundamental Γ).integral_eq_tsum' f hi).trans ((Equiv.inv Γ).tsum_eq
      (fun γ : Γ => ∫ x in (domain Γ).carrier, f (γ • x) ∂haarG d))
  rw [integral_dz Γ (continuous_period Γ hf hc), he, tsum_eq_sum (s := s),
    ← integral_finsetSum s hsum]
  · congr 1
    exact setIntegral_congr_fun (domain Γ).measurable
      fun x hx => period_eq_sum Γ (hs x ((domain Γ).sub hx))
  · intro γ hγ
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hs x ((domain Γ).sub hx) γ hγ

end KLP.Haar
