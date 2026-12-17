import KLP.Exterior.Spectral

/-! Maximum QR growth and its basic properties on the group. -/
open KLP.Haar Set Filter Topology
noncomputable section
namespace KLP.Exterior

/-- Logarithmic singular prefixes defined by compact maximization. -/
def kappa (g : G 7) : Weight 7 := fun i => ⨆ k : K, sigma g k i

theorem sigma_le_kappa (g : G 7) (k : K) (i : Index) : sigma g k i ≤ kappa g i := by
  have h : Continuous (fun l : K => sigma g l i) :=
    (continuous_apply i).comp (continuous_sigma g)
  exact le_ciSup (isCompact_range h).bddAbove k

theorem exists_max (g : G 7) (i : Index) : ∃ k : K, kappa g i = sigma g k i := by
  have h : Continuous (fun l : K => sigma g l i) :=
    (continuous_apply i).comp (continuous_sigma g)
  obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuousOn
  exact ⟨k, le_antisymm (ciSup_le fun l => hk (Set.mem_univ l)) (sigma_le_kappa _ _ _)⟩

theorem joint_sigma : Continuous (fun x : G 7 × K => sigma x.1 x.2) :=
  (continuous_weight 7).comp ((continuous_pPart 7).comp
    (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))

private theorem continuous_max {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (f : X × Y → ℝ) (m : X → ℝ) (h : Continuous f)
    (hl : ∀ x y, f (x,y) ≤ m x) (he : ∀ x, ∃ y, m x = f (x,y)) :
    Continuous m := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨y,hy⟩ := he x
    rw [hy] at hb
    have hm : Continuous (fun z : X => (z,y)) := continuous_id.prodMk continuous_const
    have hc : Continuous (fun z : X => f (z,y)) := h.comp hm
    exact Filter.mem_of_superset ((isOpen_lt continuous_const hc).mem_nhds hb)
      fun z hz => lt_of_lt_of_le hz (hl z y)
  · intro b hb
    have hs : {z | b ≤ m z} = Prod.fst '' {z : X × Y | b ≤ f z} := by
      ext z
      constructor
      · intro hz
        obtain ⟨y,hy⟩ := he z
        exact ⟨(z,y), le_trans hz hy.le, rfl⟩
      · rintro ⟨⟨z,y⟩, hz, rfl⟩
        exact le_trans hz (hl z y)
    have hc : IsClosed {z | b ≤ m z} := by
      rw [hs]
      exact isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_const h)
    exact Filter.mem_of_superset (hc.isOpen_compl.mem_nhds (not_le.mpr hb)) fun z hz =>
      (show m z < b from not_le.mp (show ¬ b ≤ m z from hz))

theorem continuous_kappa : Continuous kappa := by
  apply continuous_pi
  intro i
  exact continuous_max (fun x : G 7 × K => sigma x.1 x.2 i) (fun g => kappa g i)
    ((continuous_apply i).comp joint_sigma) (fun g k => sigma_le_kappa g k i) (fun g => exists_max g i)

theorem kappa_mul_le (g h : G 7) (i : Index) : kappa (g*h) i ≤ kappa g i + kappa h i := by
  refine ciSup_le fun k => ?_
  rw [sigma_mul, Pi.add_apply]
  exact add_le_add (sigma_le_kappa _ _ _) (sigma_le_kappa _ _ _)

@[simp] theorem kappa_mul_left (k : K) (g : G 7) : kappa (k.val * g) = kappa g := by
  funext i
  simp only [kappa, sigma, cocycle, mul_assoc, pPart_mul_left]

@[simp] theorem kappa_mul_right (g : G 7) (k : K) : kappa (g * k.val) = kappa g := by
  funext i
  apply le_antisymm
  · refine ciSup_le fun l => ?_
    rw [sigma, cocycle, mul_assoc]
    exact sigma_le_kappa g (k*l) i
  · refine ciSup_le fun l => ?_
    have h := sigma_le_kappa (g * k.val) (k⁻¹ * l) i
    simpa only [sigma, cocycle, mul_assoc, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_inv_cancel_left] using h

theorem sigma_one (g : G 7) : sigma g 1 = weight (pPart g) := by
  simp only [sigma, cocycle, Subgroup.coe_one, mul_one]

theorem sigma_positive (p : positive 7) : sigma p.val 1 = weight p := by
  rw [sigma_one]
  exact congrArg weight (by simpa only [Subgroup.coe_one, one_mul] using pPart_mul (1 : K) p)

theorem weight_le_kappa (g : G 7) (i : Index) : weight (pPart g) i ≤ kappa g i :=
  (congrFun (sigma_one g).symm i).le.trans (sigma_le_kappa _ _ _)

end KLP.Exterior
