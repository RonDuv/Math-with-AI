import KLP.Haar.Spaces
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Positive words in a bounded part of a uniform lattice

The overlap argument uses a single compact set of representatives. The
joining path only has to reach a rotation, so positive-diagonal QR suffices.
-/
open Set Topology KLP.Haar
open scoped Pointwise QuotientGroup KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

variable {d : ℕ}

theorem compact_inter_finite (Γ : Subgroup (G d)) [DiscreteTopology Γ]
    {K : Set (G d)} (hK : IsCompact K) : (K ∩ (Γ : Set (G d))).Finite := by
  have hd : IsDiscrete (Γ : Set (G d)) := isDiscrete_iff_discreteTopology.mpr inferInstance
  exact (hK.inter_right Subgroup.isClosed_of_discreteTopology).finite
    (hd.mono inter_subset_right)

theorem compact_representatives (Γ : Subgroup (G d)) [DiscreteTopology Γ]
    [CompactSpace (G d ⧸ Γ)] :
    ∃ K : Set (G d), IsCompact K ∧ 1 ∈ K ∧ ∀ x : G d, ∃ g ∈ Γ, g⁻¹ * x ∈ K := by
  obtain ⟨D,K,hK,hsub,_,h⟩ := exists_fundamental_set Γ
  refine ⟨insert 1 K, hK.insert _, mem_insert .., fun x => ?_⟩
  obtain ⟨g,hg,_⟩ := h x
  refine ⟨g.val⁻¹, Γ.inv_mem g.property, ?_⟩
  rw [inv_inv]
  exact mem_insert_of_mem _ (hsub hg)

/-- A clopen set containing the rotations contains all of SL. -/
theorem clopen_of_rotations [NeZero d] {W : Set (G d)} (hw : IsClopen W)
    (hk : (rotations d : Set (G d)) ⊆ W) (g : G d) : g ∈ W := by
  let k := kPart g
  let p := pPart g
  let M := fun t : Icc (0:ℝ) 1 => (1-t.val) • (1 : Matrix (Fin d) (Fin d) ℝ) + t.val • p.val.val
  have hm : Continuous M := (continuous_const.sub continuous_subtype_val).smul
    continuous_const |>.add (continuous_subtype_val.smul continuous_const)
  have hinv (t) : (M t).det ≠ 0 := by
    have isup : (M t).IsUpperTriangular := by
      intro i j hij
      have hp := (mem_parabolic p.val).mp p.property.1 i j hij
      have hne : i ≠ j := (ne_of_gt hij)
      simp [M, hp, hne]
    apply isup.det_ne_zero_iff.mpr
    intro i
    change M t i i ≠ 0
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul,
      mul_one]
    have h1 := t.property.1
    have h2 := t.property.2
    have h3 : 0 < p.val i i := p.property.2 i
    apply ne_of_gt
    rcases h1.eq_or_lt with ht|ht
    · rw [← ht, sub_zero, zero_mul, add_zero]
      exact zero_lt_one
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h2) (mul_pos ht h3)

  let P : Icc (0:ℝ) 1 → G d := fun t =>
    (⟨(M t).updateRow 0 ((M t).det⁻¹ • M t 0), by
      rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ (hinv t)]⟩ : G d)
  have hp : Continuous P := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    simp only [Matrix.updateRow_apply, Pi.smul_apply, smul_eq_mul]
    split
    · exact (hm.matrix_det.inv₀ hinv).mul (hm.matrix_elem _ _)
    · exact hm.matrix_elem _ _
  have hp0 : P 0 = 1 := by
    apply Subtype.ext
    have h0 : M 0 = 1 := by simp [M]
    change (M 0).updateRow 0 ((M 0).det⁻¹ • M 0 0) = 1
    rw [h0, Matrix.det_one, inv_one, one_smul, Matrix.updateRow_eq_self]
  have hp1 : P 1 = p.val := by
    apply Subtype.ext
    have h1 : M 1 = p.val.val := by simp [M]
    change (M 1).updateRow 0 ((M 1).det⁻¹ • M 1 0) = p.val.val
    rw [h1, p.val.det_coe, inv_one, one_smul, Matrix.updateRow_eq_self]
  have hpath : IsPreconnected (range fun t => k.val * P t) :=
    isPreconnected_range (continuous_const.mul hp)
  apply hpath.subset_isClopen hw
  · exact ⟨k.val, ⟨0, by dsimp only; rw [hp0, mul_one]⟩, hk k.property⟩
  · exact ⟨1, by dsimp only; rw [hp1]; exact factor g⟩


/-- Every positive-word closed set containing the finitely many overlaps
also contains every lattice element. -/
theorem finite_generators [NeZero d] (Γ : Subgroup (G d)) [DiscreteTopology Γ]
    [CompactSpace (G d ⧸ Γ)] :
    ∃ S : Finset (G d), (↑S : Set (G d)) ⊆ Γ ∧
      ∀ H : Subsemigroup (G d), (↑S : Set (G d)) ⊆ H → (Γ : Set (G d)) ⊆ H := by
  classical
  obtain ⟨K,hK,h1K,hrep⟩ := compact_representatives Γ
  obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds (1 : G d)
  let V := U ∪ (rotations d : Set (G d))
  have hV : IsCompact V := hU.union (rotations_compact _)
  have hv : V ∈ 𝓝 (1 : G d) := Filter.mem_of_superset hu subset_union_left
  have h1V : 1 ∈ V := mem_of_mem_nhds hv
  have hs := compact_inter_finite Γ ((hK.mul hV).mul hK.inv)
  refine ⟨hs.toFinset, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact inter_subset_right
  intro H hH
  rw [Set.Finite.coe_toFinset] at hH
  let W : Set (G d) := {x | ∀ g ∈ Γ, g⁻¹ * x ∈ K → g ∈ H}
  have hprop {x y : G d} (hx : x ∈ W) (hy : x⁻¹ * y ∈ V) : y ∈ W := by
    intro g hg hgK
    obtain ⟨a,ha,haK⟩ := hrep x
    have haH := hx a ha haK
    have hgH : a⁻¹ * g ∈ H := by
      apply hH
      refine ⟨?_, Γ.mul_mem (Γ.inv_mem ha) hg⟩
      apply Set.mem_mul.mpr
      refine ⟨a⁻¹ * x * (x⁻¹ * y), Set.mem_mul.mpr ⟨_, haK, _, hy, rfl⟩, (g⁻¹ * y)⁻¹, ?_, ?_⟩
      · simpa only [Set.mem_inv, inv_inv] using hgK
      · simp [mul_assoc]
    simpa using H.mul_mem haH hgH
  have hw : IsClopen W := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), isOpen_iff_mem_nhds.mpr ?_⟩
    swap
    · intro x hx
      have hcont : Continuous (fun y : G d => x⁻¹ * y) := continuous_const.mul continuous_id
      have hpre := (hcont.continuousAt (x := x)).preimage_mem_nhds
        (show V ∈ 𝓝 (x⁻¹ * x) by simpa using hv)
      exact Filter.mem_of_superset hpre (fun y hy => hprop hx hy)
    · intro x hx
      have hcont : Continuous (fun y : G d => y⁻¹ * x) := continuous_id.inv.mul continuous_const
      have hpre := (hcont.continuousAt (x := x)).preimage_mem_nhds
        (show V ∈ 𝓝 (x⁻¹ * x) by simpa using hv)
      exact Filter.mem_of_superset hpre (fun y hy hyW => hx (hprop hyW hy))
  have h1 : (1 : G d) ∈ W := by
    intro g hg hgK
    apply hH
    refine ⟨Set.mem_mul.mpr ⟨1, Set.mem_mul.mpr ⟨1,h1K,1,h1V,mul_one _⟩,
      g, ?_, one_mul _⟩,hg⟩
    simpa only [Set.mem_inv, mul_one] using hgK
  have hk : (rotations d : Set (G d)) ⊆ W := by
    intro k hk
    apply hprop h1
    rw [inv_one, one_mul]
    exact Or.inr hk
  intro g hg
  exact clopen_of_rotations hw hk g g hg (by simpa using h1K)

end KLP.Shell
