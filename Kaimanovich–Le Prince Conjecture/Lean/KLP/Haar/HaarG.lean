import KLP.Haar.UnipotentHaar
import KLP.Haar.ParabolicHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! The ambient Haar normalization and the change of variables for translated
P integrals. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal QuotientGroup KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

theorem inv_leftP (d : ℕ) : (leftP d).inv = rightP d := by
  have he : Inv.inv ∘ an d = na d ∘ Prod.map Neg.neg (invN d) := by
    funext x
    change (a x.1 * unipotent x.2)⁻¹ = unipotent (invN d x.2) * a (-x.1)
    rw [mul_inv_rev, a_neg, unipotent_invN]
  have hm := (Measure.measurePreserving_neg (volume : Measure (Weight d))).prod (invN_preserving d)
  rw [Measure.inv_def, leftP, Measure.map_map measurable_inv (an d).measurable, he,
    ← Measure.map_map (na d).measurable hm.measurable, chartVolume, hm.map_eq]
  rfl

instance rightP_invariant (d : ℕ) : (rightP d).IsMulRightInvariant := by
  rw [← inv_leftP]
  infer_instance

instance rightP_finite_on_compacts (d : ℕ) : IsFiniteMeasureOnCompacts (rightP d) :=
  Measure.IsFiniteMeasureOnCompacts.map _ (na d)

instance rightP_open_pos (d : ℕ) : (rightP d).IsOpenPosMeasure :=
  (na d).continuous.isOpenPosMeasure_map (na d).surjective

theorem map_rightP_left (p : positive d) :
    (rightP d).map (p * ·) = ENNReal.ofReal (Real.exp (-delta (weight p))) • rightP d := by
  have he : (p * ·) ∘ Inv.inv = Inv.inv ∘ (· * p⁻¹) :=
    funext fun q => by simp [mul_inv_rev]
  rw [← inv_leftP, Measure.inv_def, Measure.map_map (measurable_const_mul p) measurable_inv,
    he, ← Measure.map_map measurable_inv (measurable_mul_const _), map_leftP_right, weight_inv,
    delta_neg, Measure.map_smul _ measurable_inv.aemeasurable]

/-- Use normalized Haar on K and right Haar on P in the ordinary KP chart. -/
def haarG (d : ℕ) : Measure (G d) :=
  ((rotationHaar d).prod (rightP d)).map (coordinates d)

theorem haarG_eq_inv (d : ℕ) :
    haarG d = ((rotationHaar d).prod (leftP d)).map (invCoordinates d).symm := by
  have he : ⇑(invCoordinates d).symm = coordinates d ∘ Prod.map id Inv.inv := rfl
  rw [he, ← Measure.map_map (coordinates d).measurable (measurable_id.prodMap measurable_inv),
    ← Measure.map_prod_map _ _ measurable_id measurable_inv, Measure.map_id, ← Measure.inv_def,
    inv_leftP]
  rfl

instance haarG_finite_on_compacts (d : ℕ) : IsFiniteMeasureOnCompacts (haarG d) :=
  Measure.IsFiniteMeasureOnCompacts.map _ (coordinates d)

instance haarG_open_pos (d : ℕ) : (haarG d).IsOpenPosMeasure :=
  (coordinates d).continuous.isOpenPosMeasure_map (coordinates d).surjective

theorem haarG_haar (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (G d ⧸ Γ)] :
    (haarG d).IsHaarMeasure where
  map_mul_left_eq_self g := by
    have he : (g * ·) ∘ (invCoordinates d).symm = (invCoordinates d).symm ∘ motion g := by
      funext x
      apply (invCoordinates d).injective
      rw [Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply,
        ← Function.comp_apply (f := invCoordinates d), ← motion_comp, Function.comp_apply,
        Homeomorph.apply_symm_apply]
    have hm := motion_preserving Γ (leftP d) g
    rw [haarG_eq_inv, Measure.map_map (measurable_const_mul g) (invCoordinates d).symm.measurable,
      he, ← Measure.map_map (invCoordinates d).symm.measurable hm.measurable, hm.map_eq]

theorem haarG_right (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (G d ⧸ Γ)] :
    (haarG d).IsMulRightInvariant := by
  let _ := haarG_haar Γ
  exact right_invariant_of_cocompact Γ _

theorem haarG_inv (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (G d ⧸ Γ)] :
    (haarG d).IsInvInvariant := by
  let _ := haarG_haar Γ
  let _ := haarG_right Γ
  exact inv_invariant_of_bi _

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_rightP_left (p : positive d) (f : positive d → E) :
    (∫ v, f (p * v) ∂rightP d) = Real.exp (-delta (weight p)) • ∫ v, f v ∂rightP d := by
  have hm : MeasurableEmbedding (p * ·) := (Homeomorph.mulLeft p).measurableEmbedding
  rw [← hm.integral_map, map_rightP_left, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem integral_rightP_an (f : positive d → E) :
    (∫ p, f p ∂rightP d) =
      ∫ x, Real.exp (delta x.1) • f (an d x) ∂chartVolume d := by
  have hm : Measurable (fun p : positive d => ENNReal.ofReal (Real.exp (delta (weight p)))) :=
    ((continuous_delta d).comp (continuous_weight d)).rexp.measurable.ennreal_ofReal
  rw [rightP_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top), leftP, (an d).measurableEmbedding.integral_map]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hw : weight (an d x) = x.1 := by
    change weight (a x.1 * unipotent x.2) = _
    simp [weight_mul]
  dsimp only
  rw [hw, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem integral_haarG (f : G d → E) :
    (∫ g, f g ∂haarG d) = ∫ x, f (coordinates d x) ∂(rotationHaar d).prod (rightP d) :=
  (coordinates d).measurableEmbedding.integral_map _

end Integral

end KLP.Haar
