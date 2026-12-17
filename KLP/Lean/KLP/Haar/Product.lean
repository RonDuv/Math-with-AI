import KLP.Haar.Spaces

/-! Haar factorization in coordinates (k,p) ↦ k p⁻¹. Inverting the P coordinate
allows use of ordinary left Haar on both factors. -/

open MeasureTheory TopologicalSpace Set
open scoped ENNReal QuotientGroup KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

/-- Coordinates for which both factors carry left Haar measure. -/
def invCoordinates (d : ℕ) : G d ≃ₜ (rotations d × positive d) :=
  (coordinates d).symm.trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.inv _))

theorem invCoordinates_apply (g : G d) :
    invCoordinates d g = (kPart g, (pPart g)⁻¹) := rfl

theorem invCoordinates_translate (g : G d) (k : rotations d) (p : positive d) :
    invCoordinates d (k.val * g * (p⁻¹).val) = (k, p) * invCoordinates d g := by
  rw [invCoordinates_apply, invCoordinates_apply, kPart_mul_right, pPart_mul_right,
    kPart_mul_left, pPart_mul_left, mul_inv_rev, inv_inv]
  rfl

/-- In these coordinates the ambient bi-invariant measure is a left Haar measure
for the direct product group. -/
theorem invCoordinates_haar (ν : Measure (G d)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] :
    (ν.map (invCoordinates d)).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map ν (invCoordinates d)
  toIsOpenPosMeasure := (invCoordinates d).continuous.isOpenPosMeasure_map
    (invCoordinates d).surjective
  map_mul_left_eq_self := by
    rintro ⟨k, p⟩
    have he : ((k, p) * ·) ∘ invCoordinates d =
        invCoordinates d ∘ ((· * (p⁻¹).val) ∘ (k.val * ·)) :=
      funext fun g => (invCoordinates_translate g k p).symm
    have ht := (measurePreserving_mul_right ν (p⁻¹).val).comp
      (measurePreserving_mul_left ν k.val)
    rw [Measure.map_map (measurable_const_mul _) (invCoordinates d).measurable, he,
      ← Measure.map_map (invCoordinates d).measurable ht.measurable, ht.map_eq]

/-- Left translation on G, expressed as a skew product over the rotation action. -/
def motion (g : G d) (x : rotations d × positive d) : rotations d × positive d :=
  (act g x.1, x.2 * (cocycle g x.1)⁻¹)

theorem continuous_motion (g : G d) : Continuous (motion g) :=
  ((continuous_act g).comp continuous_fst).prodMk
    (continuous_snd.mul ((continuous_cocycle g).comp continuous_fst).inv)

theorem motion_comp (g : G d) :
    motion g ∘ invCoordinates d = invCoordinates d ∘ (g * ·) := by
  ext1 x
  simp only [Function.comp_apply, motion, invCoordinates_apply, act, cocycle,
    kPart_comp g x, pPart_comp g x, mul_inv_rev]

/-- For any normalization of left Haar on P this skew product preserves the product
measure. Unimodularity is obtained from the compact lattice quotient. -/
theorem motion_preserving (Γ : Subgroup (G d)) [DiscreteTopology Γ]
    [CompactSpace (G d ⧸ Γ)] (μP : Measure (positive d)) [μP.IsHaarMeasure] (g : G d) :
    MeasurePreserving (motion g) ((rotationHaar d).prod μP) ((rotationHaar d).prod μP) := by
  let ν : Measure (G d) := Measure.haar
  let _ : ν.IsMulRightInvariant := right_invariant_of_cocompact Γ ν
  let _ := invCoordinates_haar ν
  have he := Measure.isMulLeftInvariant_eq_smul ((rotationHaar d).prod μP)
    (ν.map (invCoordinates d))
  have hm := (continuous_motion g).measurable
  refine ⟨hm, ?_⟩
  rw [he, Measure.map_smul _ hm.aemeasurable, Measure.map_map hm (invCoordinates d).measurable,
    motion_comp, ← Measure.map_map (invCoordinates d).measurable (measurable_const_mul g),
    (measurePreserving_mul_left ν g).map_eq]

end KLP.Haar
