import Problem
import Mathlib.Topology.DiscreteSubset

/-! A measurable fundamental domain inside a compact set, obtained by disjointly
joining the images of finitely many local sections. -/

open Set MeasureTheory Topology
open scoped QuotientGroup

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

section Selector

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable [MeasurableSpace X] [BorelSpace X]

private def HasSection (p : X → Y) (U : Set Y) : Prop :=
  ∃ D K : Set X, IsCompact K ∧ D ⊆ K ∧ MeasurableSet D ∧ InjOn p D ∧ p '' D = U

private theorem HasSection.union {p : X → Y} {U V : Set Y} (h : HasSection p U)
    (h' : HasSection p V) (hp : Continuous p) (hU : IsOpen U) : HasSection p (U ∪ V) := by
  obtain ⟨D, K, hK, hDK, hD, hi, rfl⟩ := h
  obtain ⟨E, L, hL, hEL, hE, hj, rfl⟩ := h'
  let R := E \ p ⁻¹' (p '' D)
  have hd : Disjoint D R :=
    disjoint_left.mpr fun x hx hr => hr.2 ⟨x, hx, rfl⟩
  refine ⟨D ∪ R, K ∪ L, hK.union hL,
    union_subset_union hDK (sdiff_subset.trans hEL), hD.union (hE.diff
      (hU.preimage hp).measurableSet), ?_, ?_⟩
  · exact (injOn_union hd).mpr ⟨hi, hj.mono sdiff_subset,
      fun x hx _ hy hxy => hy.2 ⟨x, hx, hxy⟩⟩
  · unfold R
    rw [image_union, image_sdiff_preimage, union_sdiff_self]

/-- A surjective, open, continuous, locally injective map to a compact space has a Borel
set of representatives contained in some compact set. -/
theorem exists_bounded_section [LocallyCompactSpace X] [CompactSpace Y]
    (p : X → Y) (hp : Continuous p) (ho : IsOpenMap p) (hs : Function.Surjective p)
    (hi : ∀ x, ∃ W, IsOpen W ∧ x ∈ W ∧ InjOn p W) :
    ∃ D K : Set X, IsCompact K ∧ D ⊆ K ∧ MeasurableSet D ∧ InjOn p D ∧ p '' D = univ := by
  classical
  have hloc (x : X) : ∃ U : Set Y, IsOpen U ∧ p x ∈ U ∧ HasSection p U := by
    obtain ⟨W, hW, hx, hinj⟩ := hi x
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    let D := W ∩ interior K
    have hd : IsOpen D := hW.inter isOpen_interior
    exact ⟨p '' D, ho D hd, ⟨x, ⟨hx, mem_interior_iff_mem_nhds.mpr hxK⟩, rfl⟩,
      D, K, hK, inter_subset_right.trans interior_subset, hd.measurableSet,
      hinj.mono inter_subset_left, rfl⟩
  choose U hU hxU hsec using hloc
  obtain ⟨s, hcover⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro y _
    obtain ⟨x, rfl⟩ := hs y
    exact mem_iUnion.mpr ⟨x, hxU x⟩)
  have huniv : (⋃ x ∈ s, U x) = univ := eq_univ_of_univ_subset hcover
  change HasSection p univ
  rw [← huniv]
  clear huniv hcover
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact ⟨∅, ∅, isCompact_empty, Subset.rfl, MeasurableSet.empty, injOn_empty _, image_empty _⟩
  | @insert x s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hsec x).union ih hp (hU x)

end Selector

section Quotient

variable {H : Type*} [Group H]

/-- The fibres of this map are left subgroup orbits. -/
def invProj (Γ : Subgroup H) (x : H) : H ⧸ Γ := QuotientGroup.mk x⁻¹

theorem invProj_eq {Γ : Subgroup H} {x y : H} :
    invProj Γ x = invProj Γ y ↔ x * y⁻¹ ∈ Γ := by
  simp only [invProj, QuotientGroup.eq, inv_inv]

theorem invProj_smul {Γ : Subgroup H} (γ : Γ) (x : H) :
    invProj Γ (γ • x) = invProj Γ x := by
  rw [invProj_eq]
  change (γ : H) * x * x⁻¹ ∈ Γ
  simp

variable [TopologicalSpace H] [IsTopologicalGroup H]

theorem continuous_invProj (Γ : Subgroup H) : Continuous (invProj Γ) :=
  QuotientGroup.continuous_mk.comp continuous_inv

theorem invProj_locally_injective (Γ : Subgroup H) [DiscreteTopology Γ] (x : H) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ InjOn (invProj Γ) W := by
  obtain ⟨U, hU, hUΓ⟩ : ∃ U : Set H, IsOpen U ∧ U ∩ (Γ : Set H) = {1} :=
    discreteTopology_subtype_iff'.mp (inferInstance : DiscreteTopology Γ) 1 Γ.one_mem
  have h1 : (1 : H) ∈ U := by
    have : (1 : H) ∈ U ∩ (Γ : Set H) := by rw [hUΓ]; exact mem_singleton _
    exact this.1
  have hopen : IsOpen {z : H × H | z.1 * z.2⁻¹ ∈ U} :=
    hU.preimage (continuous_fst.mul continuous_snd.inv)
  obtain ⟨V, W, hV, hW, hxV, hxW, hVW⟩ :=
    isOpen_prod_iff.mp hopen x x (by simpa using h1)
  refine ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, ?_⟩
  intro y hy z hz he
  have hyz : y * z⁻¹ ∈ U ∩ (Γ : Set H) :=
    ⟨hVW (show (y, z) ∈ V ×ˢ W from ⟨hy.1, hz.2⟩), invProj_eq.mp he⟩
  rw [hUΓ, mem_singleton_iff, mul_inv_eq_one] at hyz
  exact hyz

theorem exists_fundamental_set [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (Γ : Subgroup H) [DiscreteTopology Γ] [CompactSpace (H ⧸ Γ)] :
    ∃ D K : Set H, IsCompact K ∧ D ⊆ K ∧ MeasurableSet D ∧ ∀ x : H, ∃! γ : Γ, γ • x ∈ D := by
  obtain ⟨D, K, hK, hDK, hD, hi, hs⟩ := exists_bounded_section (invProj Γ)
    (continuous_invProj Γ) (QuotientGroup.isOpenMap_coe.comp (isOpenMap_inv H))
    (QuotientGroup.mk_surjective.comp inv_surjective) (invProj_locally_injective Γ)
  refine ⟨D, K, hK, hDK, hD, fun x => ?_⟩
  have hproj : invProj Γ x ∈ invProj Γ '' D := by rw [hs]; exact mem_univ _
  obtain ⟨y, hy, he⟩ := hproj
  let γ : Γ := ⟨y * x⁻¹, invProj_eq.mp he⟩
  have hγ : γ • x ∈ D := by
    change y * x⁻¹ * x ∈ D
    simpa using hy
  refine ⟨γ, hγ, fun δ hδ => ?_⟩
  have h := hi hδ hγ ((invProj_smul δ x).trans (invProj_smul γ x).symm)
  exact Subtype.ext (mul_right_cancel (show (δ : H) * x = (γ : H) * x from h))

end Quotient

end KLP.Haar
