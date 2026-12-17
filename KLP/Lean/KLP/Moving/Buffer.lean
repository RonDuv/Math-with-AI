import KLP.Prefix.Ordinary
import KLP.Kernel.Source

/-! Fixed compact enlargements for the comparison of shifted kernels. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

theorem separated {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {U V : Set X} (hU : IsCompact U) (hV : IsCompact V) (h : ∀ x ∈ U, x ∉ V)
    (j : X → E) (hj : Continuous j) (hi : Function.Injective j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ U, ∀ y ∈ V, δ < ‖j y - j x‖ := by
  let d (z : X × X) := ‖j z.2 - j z.1‖
  by_cases he : (U ×ˢ V).Nonempty
  · have hc : Continuous d := ((hj.comp continuous_snd).sub (hj.comp continuous_fst)).norm
    obtain ⟨z,hz,hm⟩ := (hU.prod hV).exists_isMinOn he hc.continuousOn
    have hn : 0 < d z := norm_pos_iff.mpr (sub_ne_zero.mpr (fun eq =>
       h z.1 hz.1 ((hi eq) ▸ hz.2)))
    exact ⟨d z/2, half_pos hn, fun x hx y hy =>
      (half_lt_self hn).trans_le (hm (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩))⟩
  exact ⟨1,zero_lt_one,fun x hx y hy => (he ⟨(x,y),hx,hy⟩).elim⟩

theorem compact_margin {U : Set (G 7)} (hU : IsCompact U)
    {f : G 7 → ℝ} (hf : Continuous f) (hu : ∀ x ∈ U, 1 < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ U, ∀ y, ‖flat y - flat x‖ ≤ δ → 1 ≤ f y := by
  obtain ⟨B,_,hB⟩ := compact_sizes hU
  let V := {x : G 7 | size x ≤ B+1} ∩ {x : G 7 | f x ≤ 1}
  have hv : IsCompact V := (compact_size _).inter_right (isClosed_le hf continuous_const)
  have hd (x) (hx : x ∈ U) (hv : x ∈ V) : False := (hu x hx).not_ge hv.2
  obtain ⟨δ,hδ,hs⟩ := separated hU hv hd flat continuous_flat flat_injective
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx y hy => ?_⟩
  by_contra! hn
  have hb : size y ≤ B+1 := by
    refine (norm_le_norm_sub_add (flat y) (flat x)).trans ?_
    rw [add_comm]
    exact add_le_add (hB _ hx).1 (hy.trans (min_le_right _ _))
  exact (hs x hx y ⟨hb,hn.le⟩).not_ge (hy.trans (min_le_left _ _))

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]

structure Buffer (A : Cutoffs Γ) where
  χ : Weighting P
  ξ : Weighting (G 7)
  supp : tsupport χ.val ⊆ A.U
  δ : ℝ
  pos : 0 < δ
  src : ∀ x : G 7, pPart x ∈ tsupport A.χ → ∀ y, ‖flat y - flat x‖ ≤ δ → 1 ≤ χ.val (pPart y)
  tgt : ∀ x ∈ tsupport A.ξ, ∀ y, ‖flat y - flat x‖ ≤ δ → 1 ≤ ξ.val y


theorem weighting_enlarge {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hu : K ⊆ U) :
    ∃ χ : Weighting X, tsupport χ.val ⊆ U ∧ ∀ x ∈ K, 1 < χ.val x := by
  obtain ⟨f,hf,hk,hs,hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hu
  have ht : tsupport (fun x => 2 * f x) ⊆ tsupport ⇑f := tsupport_mul_subset_right
  refine ⟨⟨fun x => 2 * f x, continuous_const.mul f.continuous,
    IsCompact.of_isClosed_subset hk (isClosed_tsupport _) ht,
    fun x => mul_nonneg (by norm_num) (hr x).1⟩, ht.trans hs, fun x hx => ?_⟩
  change 1 < 2 * f x
  rw [show f x = 1 from hf hx]
  norm_num

theorem buffer (A : Cutoffs Γ) : Nonempty (Buffer A) := by
  obtain ⟨χ,hχ,hχ'⟩ := weighting_enlarge A.compact_χ A.open_U A.support_χ
  obtain ⟨ξ,_,hξ⟩ := weighting_enlarge A.compact_ξ isOpen_univ (subset_univ _)
  obtain ⟨δ,hδ,hs⟩ := compact_margin (compact_pPart_preimage A.compact_χ)
    (χ.cont.comp (continuous_pPart _)) (fun x hx => hχ' _ hx)
  obtain ⟨ε,hε,ht⟩ := compact_margin A.compact_ξ ξ.cont hξ
  exact ⟨⟨χ,ξ,hχ,min δ ε,lt_min hδ hε,
    fun x hx y h => hs x hx y (h.trans (min_le_left _ _)),
    fun x hx y h => ht x hx y (h.trans (min_le_right _ _))⟩⟩

end KLP.Moving
