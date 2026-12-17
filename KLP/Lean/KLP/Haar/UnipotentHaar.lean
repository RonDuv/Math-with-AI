import KLP.Haar.Affine

/-! Lebesgue Haar measure on N and inversion in strictly upper coordinates. -/

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

theorem inv_invariant_of_bi {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [T2Space H] [SecondCountableTopology H] (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    μ.IsInvInvariant := by
  let K : PositiveCompacts H := Classical.arbitrary _
  let C := (K : Set H) ∪ Inv.inv ⁻¹' (K : Set H)
  have hC : IsCompact C := K.isCompact.union
    ((Homeomorph.inv H).isProperMap.isCompact_preimage K.isCompact)
  have h0 : μ C ≠ 0 := ((Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).trans_le
    (measure_mono subset_union_left)).ne'
  have heq : Inv.inv ⁻¹' C = C := by
    ext x
    simp only [C, mem_preimage, mem_union, inv_inv, or_comm]
  let c : ℝ≥0 := Measure.haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  have hs : (c : ℝ≥0∞) * μ C = 1 * μ C := by
    rw [one_mul, ← smul_eq_mul, ← ENNReal.smul_def, ← smul_apply, ← hc, Measure.inv_def,
      Measure.map_apply measurable_inv hC.measurableSet, heq]
  rw [ENNReal.mul_left_inj h0 hC.measure_ne_top, ENNReal.coe_eq_one] at hs
  exact ⟨by rw [hc, hs, one_smul]⟩

variable {d : ℕ}

def nGroup (d : ℕ) : Subgroup (positive d) where
  carrier := {p | weight p = 0}
  one_mem' := weight_one _
  mul_mem' {p q} hp hq := by
    change weight (p * q) = 0
    rw [weight_mul, (show weight p = 0 from hp), (show weight q = 0 from hq), zero_add]
  inv_mem' {p} hp := by
    change weight p⁻¹ = 0
    rw [weight_inv, (show weight p = 0 from hp), neg_zero]

theorem nGroup_closed (d : ℕ) : IsClosed (nGroup d : Set (positive d)) :=
  isClosed_eq (continuous_weight d) continuous_const

namespace Borel
scoped instance nGroupMeasurable (d : ℕ) : MeasurableSpace (nGroup d) := borel _
scoped instance nGroupBorel (d : ℕ) : BorelSpace (nGroup d) := ⟨rfl⟩
scoped instance nGroupLocallyCompact (d : ℕ) : LocallyCompactSpace (nGroup d) :=
  (nGroup_closed d).locallyCompactSpace
scoped instance nGroupSecondCountable (d : ℕ) : SecondCountableTopology (nGroup d) :=
  (IsEmbedding.subtypeVal (p := fun p : positive d => p ∈ nGroup d)).secondCountableTopology
end Borel

def nHomeo (d : ℕ) : NCoords d ≃ₜ nGroup d where
  toFun v := ⟨unipotent v, weight_unipotent v⟩
  invFun n := entries n.val.val.val
  left_inv := entries_unipotent
  right_inv n := Subtype.ext (of_weight_zero n.property)
  continuous_toFun := (continuous_unipotent d).subtype_mk _
  continuous_invFun := (continuous_entryMap d).comp continuous_subtype_val

def haarN (d : ℕ) : Measure (nGroup d) := volume.map (nHomeo d)

instance haarN_left (d : ℕ) : (haarN d).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map _ (nHomeo d)
  toIsOpenPosMeasure := (nHomeo d).continuous.isOpenPosMeasure_map (nHomeo d).surjective
  map_mul_left_eq_self n := by
    have he : (n * ·) ∘ nHomeo d =
        nHomeo d ∘ (fun v => entries n.val.val.val + preMul n.val v) := by
      funext v
      apply (nHomeo d).symm.injective
      rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
      exact entries_preMul n.val v
    have hdet : LinearMap.det (preMul n.val) = Real.exp (-0) := by
      simp [det_preMul, show weight n.val = 0 from n.property]
    ext A hA
    rw [haarN, Measure.map_map (measurable_const_mul n) (nHomeo d).measurable,
      Measure.map_apply ((measurable_const_mul n).comp (nHomeo d).measurable) hA,
      Measure.map_apply (nHomeo d).measurable hA, he, preimage_comp, affine_preimage hdet,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]

instance haarN_right (d : ℕ) : (haarN d).IsMulRightInvariant where
  map_mul_right_eq_self n := by
    have he : (· * n) ∘ nHomeo d =
        nHomeo d ∘ (fun v => entries n.val.val.val + postMul n.val v) := by
      funext v
      apply (nHomeo d).symm.injective
      rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
      exact entries_postMul n.val v
    have hdet : LinearMap.det (postMul n.val) = Real.exp (-0) := by
      simp [det_postMul, show weight n.val = 0 from n.property]
    ext A hA
    rw [haarN, Measure.map_map (measurable_mul_const n) (nHomeo d).measurable,
      Measure.map_apply ((measurable_mul_const n).comp (nHomeo d).measurable) hA,
      Measure.map_apply (nHomeo d).measurable hA, he, preimage_comp, affine_preimage hdet,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]

instance haarN_inv (d : ℕ) : (haarN d).IsInvInvariant := inv_invariant_of_bi _

def invN (d : ℕ) : NCoords d ≃ₜ NCoords d :=
  ((nHomeo d).trans (Homeomorph.inv _)).trans (nHomeo d).symm

theorem unipotent_invN (v : NCoords d) :
    unipotent (invN d v) = (unipotent v)⁻¹ :=
  of_weight_zero (p := (unipotent v)⁻¹) (by rw [weight_inv, weight_unipotent, neg_zero])

theorem invN_preserving (d : ℕ) : MeasurePreserving (invN d) volume volume := by
  have hm : MeasurePreserving (nHomeo d) volume (haarN d) := ⟨(nHomeo d).measurable, rfl⟩
  have hm' : MeasurePreserving (nHomeo d).symm (haarN d) volume := by
    refine ⟨(nHomeo d).symm.measurable, ?_⟩
    rw [haarN, Measure.map_map (nHomeo d).symm.measurable (nHomeo d).measurable,
      (nHomeo d).symm_comp_self, Measure.map_id]
  exact hm'.comp ((Measure.measurePreserving_inv _).comp hm)

end KLP.Haar
