import KLP.Haar.Product
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The forward Jacobian on the rotation group in terms of the modular character
of the positive upper triangular subgroup. -/

open Set MeasureTheory TopologicalSpace
open scoped ENNReal NNReal QuotientGroup KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

/-- Forward density of g acting on rotation Haar. The point k is the output rotation. -/
def jacobian (g : G d) (k : rotations d) : ℝ≥0∞ :=
  Measure.modularCharacterFun ((cocycle g⁻¹ k)⁻¹)

theorem jacobian_pos (g : G d) (k : rotations d) : 0 < jacobian g k :=
  ENNReal.coe_pos.mpr (Measure.modularCharacterFun_pos _)

theorem jacobian_ne_top (g : G d) (k : rotations d) : jacobian g k ≠ ∞ :=
  ENNReal.coe_ne_top

theorem jacobian_mul (g h : G d) (k : rotations d) :
    jacobian (g * h) k = jacobian g k * jacobian h (act g⁻¹ k) := by
  unfold jacobian
  rw [mul_inv_rev, cocycle_mul, mul_inv_rev, Measure.modularCharacterFun_map_mul,
    ENNReal.coe_mul]

theorem jacobian_act (g : G d) (k : rotations d) :
    jacobian g (act g k) = Measure.modularCharacterFun (cocycle g k) := by
  rw [jacobian, cocycle_inverse, inv_inv]

private def patch (d : ℕ) : PositiveCompacts (positive d) := Classical.arbitrary _

private abbrev μP (d : ℕ) : Measure (positive d) := Measure.haarMeasure (patch d)

private theorem patch_mass (g : G d) (k : rotations d) :
    μP d ((· * (cocycle g⁻¹ k)⁻¹) ⁻¹' (patch d : Set (positive d))) = jacobian g k := by
  rw [← Measure.map_apply (measurable_mul_const _) (patch d).isCompact.measurableSet,
    Measure.map_right_mul_eq_modularCharacterFun_smul, smul_apply, ENNReal.smul_def,
    smul_eq_mul, Measure.haarMeasure_self, mul_one]
  rfl

theorem jacobian_measurable (g : G d) : Measurable (jacobian g) := by
  let W := (fun x => (motion g⁻¹ x).2) ⁻¹' (patch d : Set (positive d))
  have hW : MeasurableSet W := (continuous_motion g⁻¹).snd.measurable
    (patch d).isCompact.measurableSet
  have h : jacobian g = fun k => μP d (Prod.mk k ⁻¹' W) :=
    funext fun k => (patch_mass g k).symm
  rw [h]
  exact measurable_measure_prodMk_left hW

/-- Evaluate the product invariance identity on a rectangle of unit P volume.
Its fibres give the precise forward density including the inverse on the cocycle. -/
theorem act_preimage_measure (Γ : Subgroup (G d)) [DiscreteTopology Γ]
    [CompactSpace (G d ⧸ Γ)] (g : G d) {U : Set (rotations d)} (hU : isBorel U) :
    rotationHaar d (act g ⁻¹' U) = ∫⁻ k in U, jacobian g k ∂rotationHaar d := by
  let V := act g ⁻¹' U
  let C : Set (positive d) := patch d
  let W := motion g⁻¹ ⁻¹' (V ×ˢ C)
  have hV : MeasurableSet V := (continuous_act g).measurable hU
  have hC : MeasurableSet C := (patch d).isCompact.measurableSet
  have hW : MeasurableSet W := (continuous_motion g⁻¹).measurable (hV.prod hC)
  have hpres := (motion_preserving Γ (μP d) g⁻¹).measure_preimage
    (hV.prod hC).nullMeasurableSet
  have hfiber (k : rotations d) :
      μP d (Prod.mk k ⁻¹' W) = U.indicator (jacobian g) k := by
    have hset : Prod.mk k ⁻¹' W = {p : positive d | k ∈ U ∧ p * (cocycle g⁻¹ k)⁻¹ ∈ C} := by
      ext p
      simp only [W, V, mem_preimage, motion, mem_prod, ← act_mul, mul_inv_cancel, act_one,
        mem_ofPred_eq]
    rw [hset]
    by_cases hk : k ∈ U
    · simp only [hk, true_and, indicator_of_mem]
      exact patch_mass g k
    · simp [hk]
  calc
    rotationHaar d (act g ⁻¹' U) = ((rotationHaar d).prod (μP d)) (V ×ˢ C) := by
      rw [Measure.prod_prod, show μP d C = 1 from Measure.haarMeasure_self, mul_one]
    _ = ((rotationHaar d).prod (μP d)) W := hpres.symm
    _ = ∫⁻ k, U.indicator (jacobian g) k ∂rotationHaar d := by
      rw [Measure.prod_apply hW]
      exact lintegral_congr hfiber
    _ = _ := lintegral_indicator hU (jacobian g)

theorem map_act (Γ : Subgroup (G d)) [DiscreteTopology Γ]
    [CompactSpace (G d ⧸ Γ)] (g : G d) :
    (rotationHaar d).map (act g) = (rotationHaar d).withDensity (jacobian g) := by
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply (continuous_act g).measurable hU, withDensity_apply _ hU]
  exact act_preimage_measure Γ g hU

/-- Continuity follows by expressing the modular character as the ratio of a
translated compactly supported integral to its value at the identity. -/
theorem continuous_modular_real {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] :
    Continuous fun g : H => (Measure.modularCharacterFun g : ℝ) := by
  obtain ⟨f, hf⟩ := exists_continuous_nonneg_pos (1 : H)
  have h := continuous_integral_apply_inv_mul (μ := μ.inv) f.continuous hf.1
  apply (h.div_const (∫ x, f x ∂μ)).congr
  intro g
  have hi : MeasurableEmbedding (Inv.inv : H → H) := (Homeomorph.inv H).measurableEmbedding
  rw [Measure.modularCharacterFun_eq_haarScalarFactor μ g,
    Measure.haarScalarFactor_eq_integral_div_of_continuous_nonneg_pos _ _ hf,
    integral_map (measurable_mul_const g).aemeasurable f.continuous.aestronglyMeasurable,
    Measure.inv_def, hi.integral_map]
  simp

theorem continuous_jacobian_real (g : G d) :
    Continuous fun k => (jacobian g k).toReal :=
  (continuous_modular_real (μP d)).comp (continuous_cocycle g⁻¹).inv

end KLP.Haar
