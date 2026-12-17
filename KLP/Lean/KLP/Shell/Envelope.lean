import KLP.Shell.Defect
import KLP.Shell.Scale
import KLP.Shell.Packing

/-! One envelope evaluated in the two ambient Haar charts. -/
open KLP.Haar KLP.Exterior MeasureTheory
open scoped ENNReal QuotientGroup KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

inductive View where
  | input
  | output

namespace View

/-- In the input view x = gk', and in the output view x = g⁻¹k. -/
def proj : View → G 7 → positive 7
  | input => pPart
  | output => fun x => (pPart x)⁻¹

def cost : View → Weight 7 → ℝ
  | input => delta
  | output => fun _ => 0

theorem cost_diff (w : View) (s t : Weight 7) :
    |w.cost s - w.cost t| ≤ 12 * ‖s - t‖ := by
  cases w
  · exact abs_delta_sub_le s t
  · simp [cost]

end View

def envelope (b : Weight 7) (L : ℝ) (p : positive 7) : ℝ :=
  scale b L (weight p) * KLP.Rows.rowDensity (3/4) (nAfter p)

def mass : ℝ := core_mass * ∫ v : NCoords 7, KLP.Rows.rowDensity (3/4) v

theorem mass_nonneg : 0 ≤ mass := mul_nonneg core_mass_nonneg
  (integral_nonneg (fun _ => (Real.exp_pos _).le))

theorem envelope_an (b : Weight 7) (L : ℝ) (x : Weight 7 × NCoords 7) :
    envelope b L (an 7 x) = scale b L x.1 * KLP.Rows.rowDensity (3/4) x.2 := by
  change envelope b L (a x.1 * unipotent x.2) = _
  simp [envelope, weight_mul]

theorem envelope_integrable (b : Weight 7) {L : ℝ} (hL : 0 < L) :
    Integrable (envelope b L) (leftP 7) := by
  rw [leftP, (an 7).measurableEmbedding.integrable_map_iff]
  simp only [Function.comp_def, envelope_an]
  exact (integrable_scale b hL).mul_prod (KLP.Rows.integrable_rows 7 (by norm_num))

theorem envelope_integral (b : Weight 7) {L : ℝ} (hL : 0 < L) :
    (∫ p, envelope b L p ∂leftP 7) = L ^ 6 * mass := by
  rw [leftP, (an 7).measurableEmbedding.integral_map]
  simp only [envelope_an]
  rw [chartVolume, integral_prod_mul, integral_scale b hL, mass, mul_assoc]

/-- Cancel the density in the primal chart. -/
def compensated (F : positive 7 → ℝ) (p : positive 7) :=
  Real.exp (-delta (weight p)) * F p

theorem compensated_identity (F : positive 7 → ℝ) (p : positive 7) :
    (ENNReal.ofReal (Real.exp (delta (weight p)))).toReal • compensated F p = F p := by
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, compensated,
    ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem compensated_integrable {F : positive 7 → ℝ} (hF : Integrable F (leftP 7)) :
    Integrable (compensated F) (rightP 7) := by
  rw [rightP_eq_withDensity, integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun p : positive 7 => ENNReal.ofReal (Real.exp (delta (weight p)))) from (((continuous_delta 7).comp (continuous_weight 7)).rexp.measurable.ennreal_ofReal))
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [compensated_identity] using hF

theorem compensated_integral (F : positive 7 → ℝ) :
    (∫ p, compensated F p ∂rightP 7) = ∫ p, F p ∂leftP 7 := by
  rw [rightP_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun p : positive 7 => ENNReal.ofReal (Real.exp (delta (weight p)))) from (((continuous_delta 7).comp (continuous_weight 7)).rexp.measurable.ennreal_ofReal))
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [compensated_identity]

namespace View

def test (w : View) (b : Weight 7) (L : ℝ) (x : G 7) :=
  Real.exp (-w.cost (weight (w.proj x))) * envelope b L (w.proj x)

theorem test_nonneg (w : View) (b : Weight 7) (L : ℝ) (x : G 7) : 0 ≤ w.test b L x :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (core_pos _).le (Real.exp_pos _).le)

theorem test_input (b : Weight 7) (L : ℝ) (z : rotations 7 × positive 7) :
    input.test b L (coordinates 7 z) = compensated (envelope b L) z.2 := by
  rcases z with ⟨k,p⟩
  simp only [test, proj, cost, coordinates_apply, pPart_mul, compensated]

theorem test_output (b : Weight 7) (L : ℝ) (z : rotations 7 × positive 7) :
    output.test b L ((invCoordinates 7).symm z) = envelope b L z.2 := by
  rcases z with ⟨k,p⟩
  change output.test b L (k.val * (p⁻¹).val) = _
  simp only [test, proj, cost, pPart_mul, inv_inv, neg_zero, Real.exp_zero, one_mul]

theorem test_integrable (w : View) (b : Weight 7) {L : ℝ} (hL : 0 < L) :
    Integrable (w.test b L) (haarG 7) := by
  cases w with
  | input =>
    rw [haarG, (coordinates 7).measurableEmbedding.integrable_map_iff]
    simp only [Function.comp_def, test_input]
    exact (compensated_integrable (envelope_integrable b hL)).comp_snd _
  | output =>
    rw [haarG_eq_inv, (invCoordinates 7).symm.measurableEmbedding.integrable_map_iff]
    simp only [Function.comp_def, test_output]
    exact (envelope_integrable b hL).comp_snd _

theorem test_integral (w : View) (b : Weight 7) {L : ℝ} (hL : 0 < L) :
    (∫ g, w.test b L g ∂haarG 7) = L ^ 6 * mass := by
  cases w with
  | input =>
    rw [integral_haarG]
    simp only [test_input]
    rw [integral_fun_snd, compensated_integral, envelope_integral b hL]
    simp [measureReal_def, rotationHaar_univ]
  | output =>
    rw [haarG_eq_inv, (invCoordinates 7).symm.measurableEmbedding.integral_map]
    simp only [test_output]
    rw [integral_fun_snd, envelope_integral b hL]
    simp [measureReal_def, rotationHaar_univ]

end View
end KLP.Shell
