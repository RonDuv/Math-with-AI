import KLP.Haar.Selector
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Discreteness and compactness of the quotient imply unimodularity of the ambient group
and the existence of the invariant probability in the definition of `KLP.Lattice`. -/

open Set MeasureTheory Topology
open scoped ENNReal NNReal QuotientGroup

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable [MeasurableSpace H] [BorelSpace H]

/-- Right translations commute with the subgroup acting on the left. -/
theorem fundamental_preimage_mul_right {Γ : Subgroup H} (ν : Measure H)
    {D : Set H} (hD : MeasurableSet D) (hrep : ∀ x : H, ∃! γ : Γ, γ • x ∈ D) (g : H) :
    IsFundamentalDomain Γ ((· * g) ⁻¹' D) ν := by
  apply IsFundamentalDomain.mk' (hD.preimage (measurable_mul_const g)).nullMeasurableSet
  intro x
  simpa only [mem_preimage, smul_mul_assoc] using hrep (x * g)

variable [LocallyCompactSpace H]

/-- Since all fundamental domains have equal volume, the modular factor for each
right translation fixes a positive finite mass, hence is one. -/
theorem right_invariant_of_fundamental_set {Γ : Subgroup H} [Countable Γ]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.InnerRegular]
    {D : Set H} (hD : MeasurableSet D) (hrep : ∀ x : H, ∃! γ : Γ, γ • x ∈ D)
    (hfin : ν D ≠ ∞) : ν.IsMulRightInvariant := by
  have hfd : IsFundamentalDomain Γ D ν := .mk' hD.nullMeasurableSet hrep
  have hpos := hfd.measure_ne_zero (NeZero.ne ν)
  constructor
  intro g
  have heq := (fundamental_preimage_mul_right ν hD hrep g).measure_eq hfd
  have hmap := Measure.map_right_mul_eq_modularCharacterFun_smul ν g
  have hmod : (Measure.modularCharacterFun g : ℝ≥0∞) * ν D = 1 * ν D := by
    rw [one_mul, ← smul_eq_mul, ← ENNReal.smul_def, ← smul_apply, ← hmap,
      Measure.map_apply (measurable_mul_const g) hD]
    exact heq
  rw [ENNReal.mul_left_inj hpos hfin, ENNReal.coe_eq_one] at hmod
  rw [hmap, hmod, one_smul]

variable [SecondCountableTopology H]

theorem right_invariant_of_cocompact (Γ : Subgroup H) [DiscreteTopology Γ]
    [CompactSpace (H ⧸ Γ)] (ν : Measure H) [ν.IsHaarMeasure] [ν.InnerRegular] :
    ν.IsMulRightInvariant := by
  let _ : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨D, K, hK, hDK, hD, hrep⟩ := exists_fundamental_set Γ
  exact right_invariant_of_fundamental_set ν hD hrep
    ((measure_mono hDK).trans_lt hK.measure_lt_top).ne

/-- Normalize a finite restriction of Haar and send x to x⁻¹Γ. This convention sends
right multiplication by g⁻¹ to the left action of g on the quotient. -/
theorem quotient_probability [T2Space H] (Γ : Subgroup H) [DiscreteTopology Γ]
    [CompactSpace (H ⧸ Γ)] :
    ∃ v : BorelMeasure (H ⧸ Γ), v univ = 1 ∧
      ∀ (g : H) (A : Set (H ⧸ Γ)), isBorel A →
        v ((fun x : H ⧸ Γ => g • x) ⁻¹' A) = v A := by
  let _ : MeasurableSpace (H ⧸ Γ) := borel _
  let _ : BorelSpace (H ⧸ Γ) := ⟨rfl⟩
  let _ : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨D, K, hK, hDK, hD, hrep⟩ := exists_fundamental_set Γ
  let ν : Measure H := Measure.haar
  have hfd : IsFundamentalDomain Γ D ν := .mk' hD.nullMeasurableSet hrep
  have hpos := hfd.measure_ne_zero (NeZero.ne ν)
  have hfin : ν D ≠ ∞ := ((measure_mono hDK).trans_lt hK.measure_lt_top).ne
  let _ : ν.IsMulRightInvariant := right_invariant_of_fundamental_set ν hD hrep hfin
  let p := invProj Γ
  have hp : Measurable p := (continuous_invProj Γ).measurable
  let v : BorelMeasure (H ⧸ Γ) := (ν D)⁻¹ • (ν.restrict D).map p
  have hv (A : Set (H ⧸ Γ)) (hA : isBorel A) : v A = (ν D)⁻¹ * ν (p ⁻¹' A ∩ D) := by
    unfold v
    rw [smul_apply, smul_eq_mul, Measure.map_apply hp hA, Measure.restrict_apply (hp hA)]
  refine ⟨v, ?_, fun g A hA => ?_⟩
  · rw [hv _ MeasurableSet.univ, preimage_univ, univ_inter, ENNReal.inv_mul_cancel hpos hfin]
  have hg : isBorel ((fun x : H ⧸ Γ => g • x) ⁻¹' A) :=
    (continuous_const_smul (T := H ⧸ Γ) g).borel_measurable hA
  rw [hv _ hg, hv A hA]
  have hh : p ⁻¹' ((fun x : H ⧸ Γ => g • x) ⁻¹' A) =
      (· * g⁻¹) ⁻¹' (p ⁻¹' A) := by
    ext x
    simp only [mem_preimage, p, invProj, mul_inv_rev, inv_inv]
    rfl
  have hi (γ : Γ) : (fun x => γ • x) ⁻¹' (p ⁻¹' ((fun x : H ⧸ Γ => g • x) ⁻¹' A)) =
      p ⁻¹' ((fun x : H ⧸ Γ => g • x) ⁻¹' A) := by
    ext x
    simp only [mem_preimage, p, invProj_smul]
  rw [hfd.measure_set_eq (fundamental_preimage_mul_right ν hD hrep g⁻¹) (hp hg) hi, hh,
      ← preimage_inter, measure_preimage_mul_right]

/-- The closed determinant-one subspace of the ambient matrix space is locally compact. -/
theorem locallyCompact_G (d : ℕ) : LocallyCompactSpace (G d) := by
  let _ : LocallyCompactSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin d → Fin d → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

theorem lattice_of_compact {d : ℕ} (Γ : Subgroup (G d)) [DiscreteTopology Γ]
    [CompactSpace (G d ⧸ Γ)] : Lattice Γ := by
  let _ : MeasurableSpace (G d) := borel _
  let _ : BorelSpace (G d) := ⟨rfl⟩
  let _ : LocallyCompactSpace (G d) := locallyCompact_G d
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let _ : SecondCountableTopology (G d) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  let _ : T2Space (G d) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.t2Space
  exact ⟨inferInstance, quotient_probability Γ⟩

end KLP.Haar
