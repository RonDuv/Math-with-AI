import KLP.Haar.PeriodLemmas

/-! Continuous parameters in sums over representatives. -/

open Set MeasureTheory Topology Filter
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} (Γ : Subgroup (G d))
variable {E : Type*} [NormedAddCommGroup E]

theorem exists_rep_ne_zero {z : Z Γ} {f : G d → E} (hz : period Γ f z ≠ 0) :
    ∃ x, invProj Γ x = z ∧ f x ≠ 0 := by
  by_contra hn
  push Not at hn
  exact hz (period_eq_zero Γ hn)

theorem invProj_prod_quotient (X : Type*) [TopologicalSpace X] :
    IsQuotientMap (Prod.map (id : X → X) (invProj Γ)) := by
  have ho : IsOpenMap (invProj Γ) := QuotientGroup.isOpenMap_coe.comp (isOpenMap_inv _)
  exact (IsOpenMap.id.prodMap ho).isQuotientMap (continuous_id.prodMap (continuous_invProj Γ))
    (Function.surjective_id.prodMap (invProj_surjective Γ))

theorem continuous_period_param [DiscreteTopology Γ] {X : Type*} [TopologicalSpace X]
    {f : X → G d → E} {K : Set (G d)} (hK : IsCompact K)
    (hf : Continuous (fun v : X × G d => f v.1 v.2))
    (hs : ∀ a, Function.support (f a) ⊆ K) :
    Continuous (fun v : X × Z Γ => period Γ (f v.1) v.2) := by
  rw [(invProj_prod_quotient Γ X).continuous_iff, continuous_iff_continuousAt]
  intro v
  obtain ⟨L, hL, hv⟩ := exists_compact_mem_nhds v.2
  let hfin := finite_translates Γ hL hK
  let s := hfin.toFinset
  have hsum : Continuous (fun u : X × G d => ∑ γ ∈ s, f u.1 (γ • u.2)) :=
    continuous_finsetSum _ fun γ _ =>
      hf.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  refine hsum.continuousAt.congr_of_eventuallyEq ?_
  refine eventually_of_mem (continuous_snd.continuousAt.preimage_mem_nhds hv) fun u hu => ?_
  change period Γ (f u.1) (invProj Γ u.2) = ∑ γ ∈ s, f u.1 (γ • u.2)
  refine period_eq_sum Γ fun γ hγ => ?_
  by_contra hn
  exact hγ (hfin.mem_toFinset.mpr ⟨u.2, hu, hs u.1 hn⟩)

end KLP.Haar
