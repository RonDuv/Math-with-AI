import KLP.Haar.Affine
import KLP.Haar.ChartMoves
import KLP.Haar.Jacobian

/-! Haar measures in both P charts and the explicit rotation Jacobian. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

theorem map_anLeft (p : positive d) :
    (chartVolume d).map (anLeft p) = chartVolume d := by
  refine (map_fibres_const (ν := (volume : Measure (NCoords d))) (c := 1)
    (continuous_anLeft p).measurable (measurePreserving_add_left volume (weight p))
    (anLeft_fst p) ?_).trans (one_smul _ _)
  intro t A _
  simp only [anLeft_snd]
  have hdet : LinearMap.det (preMul (leftShear p t)) = Real.exp (-0) := by
    simp [det_preMul]
  rw [affine_preimage hdet, Real.exp_zero, ENNReal.ofReal_one]

theorem map_anRight (p : positive d) :
    (chartVolume d).map (anRight p) =
      ENNReal.ofReal (Real.exp (delta (weight p))) • chartVolume d := by
  refine map_fibres_const (continuous_anRight p).measurable
    (measurePreserving_add_right volume (weight p)) (anRight_fst p) ?_
  intro t A _
  simp only [anRight_snd]
  exact affine_preimage (det_rightLinear p) _ _

theorem map_an_na (d : ℕ) :
    (chartVolume d).map ((an d).symm ∘ na d) =
      (chartVolume d).withDensity (fun z => ENNReal.ofReal (Real.exp (delta z.1))) := by
  refine map_fibres (c := fun t => ENNReal.ofReal (Real.exp (delta t)))
    ((an d).symm.measurable.comp (na d).measurable) (MeasurePreserving.id _)
    (continuous_delta d).rexp.measurable.ennreal_ofReal an_na_fst ?_
  intro t A _
  simp only [Function.comp_apply, an_na_snd, id_eq]
  simpa only [weight_a] using affine_preimage (det_rightLinear (a t)) (rightShift (a t)) A

/-- Normalization with Lebesgue measure in the coordinates (t, v) ↦ a(t) n(v). -/
def leftP (d : ℕ) : Measure (positive d) := (chartVolume d).map (an d)

/-- Normalization with Lebesgue measure in the coordinates (t, v) ↦ n(v) a(t). -/
def rightP (d : ℕ) : Measure (positive d) := (chartVolume d).map (na d)

instance leftP_haar (d : ℕ) : (leftP d).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map _ (an d)
  toIsOpenPosMeasure := (an d).continuous.isOpenPosMeasure_map (an d).surjective
  map_mul_left_eq_self p := by
    have he : (p * ·) ∘ an d = an d ∘ anLeft p :=
      funext fun x => ((an d).apply_symm_apply _).symm
    rw [leftP, Measure.map_map (measurable_const_mul p) (an d).measurable, he,
      ← Measure.map_map (an d).measurable (continuous_anLeft p).measurable, map_anLeft]

theorem map_leftP_right (p : positive d) :
    (leftP d).map (· * p) = ENNReal.ofReal (Real.exp (delta (weight p))) • leftP d := by
  have he : (· * p) ∘ an d = an d ∘ anRight p :=
    funext fun x => ((an d).apply_symm_apply _).symm
  rw [leftP, Measure.map_map (measurable_mul_const p) (an d).measurable, he,
    ← Measure.map_map (an d).measurable (continuous_anRight p).measurable, map_anRight,
    Measure.map_smul _ (an d).measurable.aemeasurable]

theorem modularCharacterFun_eq (p : positive d) :
    (Measure.modularCharacterFun p : ℝ≥0∞) = ENNReal.ofReal (Real.exp (delta (weight p))) := by
  let U : PositiveCompacts (positive d) := Classical.arbitrary _
  have h0 : leftP d (U : Set (positive d)) ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior _ U.interior_nonempty).ne'
  have he := (Measure.map_right_mul_eq_modularCharacterFun_smul (leftP d) p).symm.trans
    (map_leftP_right p)
  apply (ENNReal.mul_left_inj h0 U.isCompact.measure_ne_top).mp
  rw [← smul_eq_mul, ← ENNReal.smul_def, ← smul_apply, he, smul_apply, smul_eq_mul]

theorem jacobian_eq_exp (g : G d) (k : rotations d) :
    (jacobian g k).toReal = Real.exp (delta (-sigma g⁻¹ k)) := by
  rw [jacobian, modularCharacterFun_eq, weight_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

theorem rightP_eq_withDensity (d : ℕ) :
    rightP d = (leftP d).withDensity (fun p => ENNReal.ofReal (Real.exp (delta (weight p)))) := by
  have he : na d = an d ∘ ((an d).symm ∘ na d) :=
    funext fun _ => ((an d).apply_symm_apply _).symm
  have hm := (an d).symm.measurable.comp (na d).measurable
  rw [rightP, he, ← Measure.map_map (an d).measurable hm, map_an_na]
  ext A hA
  rw [Measure.map_apply (an d).measurable hA, withDensity_apply _ ((an d).measurable hA),
    withDensity_apply _ hA, leftP, setLIntegral_map (f := fun p => ENNReal.ofReal (Real.exp (delta (weight p)))) hA
      ((continuous_delta d).comp (continuous_weight d)).rexp.measurable.ennreal_ofReal
      (an d).measurable]
  refine lintegral_congr fun x => ?_
  change ENNReal.ofReal _ = ENNReal.ofReal (Real.exp (delta (weight (a x.1 * unipotent x.2))))
  rw [weight_mul, weight_a, weight_unipotent, add_zero]

end KLP.Haar
