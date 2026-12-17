import KLP.Spectral.Cancellation
import KLP.Spectral.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate the exactly cancelling linear motion before estimating the
nonlinear remainder. The speed may depend on the operator parameter. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral.Action

variable {H F Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  (X : Action ℝ H) (Y : Action ℝ F)

def drift (μ : Measure Ω) (T : Ω → H →L[ℂ] F) (c : Ω → ℝ) (f : H) (v : ℝ) : F :=
  ∫ p, Y.act (-(c p)*v) (T p (X.act v f)) ∂μ

variable {μ : Measure Ω} [SFinite μ] {T : Ω → H →L[ℂ] F} {c w : Ω → ℝ}

omit [CompleteSpace H] [CompleteSpace F] [SFinite μ] in
theorem integrable_drift_kernel {K : ℝ} (hK : 0 < K)
    (hT : Continuous (fun p : Ω × H ↦ T p.1 p.2)) (hc : Continuous c)
    (hw : Integrable w μ) (hb : ∀ p u, ‖T p u‖ ≤ w p * ‖u‖) (f : H) :
    Integrable (fun x : ℝ × Ω ↦ cutoff K x.1 • Y.act (-(c x.2)*x.1) (T x.2 (X.act x.1 f)))
      (volume.prod μ) := by
  have hcont : Continuous (fun x : ℝ × Ω ↦
      Y.act (-(c x.2)*x.1) (T x.2 (X.act x.1 f))) := by
    exact Y.continuous_act.comp (((hc.comp continuous_snd).neg.mul continuous_fst).prodMk
      (hT.comp (continuous_snd.prodMk ((X.strong f).comp continuous_fst))))
  have hcut : Continuous (fun x : ℝ × Ω ↦ cutoff K x.1) :=
    continuous_const.mul (kernel.continuous.comp (continuous_const.mul continuous_fst))
  apply ((integrable_cutoff hK).norm.mul_prod (hw.mul_const ‖f‖)).mono'
    (hcut.smul hcont).aestronglyMeasurable
  filter_upwards with x
  change ‖cutoff K x.1 • Y.act (-(c x.2)*x.1) (T x.2 (X.act x.1 f))‖ ≤ _
  rw [norm_smul, LinearIsometryEquiv.norm_map]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [LinearIsometryEquiv.norm_map] using hb x.2 (X.act x.1 f)

/-- An input with a spectral gap annihilates the low projection of the averaged main term.
The approximation hypothesis only has to control the residual after projection. -/
theorem norm_proj_of_drift {K A B C D : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hT : Continuous (fun p : Ω × H ↦ T p.1 p.2)) (hc : Continuous c)
    (hw : Integrable w μ) (hb : ∀ p u, ‖T p u‖ ≤ w p * ‖u‖)
    (hsep : ∀ p, T p = 0 ∨ 2*K + |c p| * B ≤ A) (f : H)
    (hf : X.proj (measurable_low A) f = 0) (g : F)
    (h : ∀ v, ‖Y.proj (measurable_low B) (g - X.drift Y μ T c f v)‖ ≤
      C*|v| + D*|v|^2) :
    ‖Y.proj (measurable_low B) g‖ ≤ C*(firstMoment/K) + D*(secondMoment/K^2) := by
  let P := Y.proj (measurable_low B)
  let M := fun v p ↦ cutoff K v • Y.act (-(c p)*v) (T p (X.act v f))
  have hM : Integrable (Function.uncurry M) (volume.prod μ) :=
    X.integrable_drift_kernel Y hK hT hc hw hb f
  have he (v : ℝ) : (∫ p, M v p ∂μ) = cutoff K v • X.drift Y μ T c f v := by
    unfold M drift
    rw [integral_smul]
  have hi := hM.integral_prod_left
  change Integrable (fun v ↦ ∫ p, M v p ∂μ) at hi
  have hi' : Integrable (fun p ↦ ∫ v, M v p) μ := hM.integral_prod_right
  have hz : (∫ v, P (∫ p, M v p ∂μ)) = 0 := by
    rw [P.integral_comp_comm hi, integral_integral_swap hM,
      ← P.integral_comp_comm hi']
    apply integral_eq_zero_of_ae
    filter_upwards with p
    change P (X.linearPart Y K (c p) (T p) f) = 0
    rcases hsep p with hp | hp
    · simp [hp, linearPart]
    exact X.proj_linearPart_zero Y hK hB hp (T p) f hf
  have hid : (∫ v, cutoff K v • P (g - X.drift Y μ T c f v)) = P g := by
    have he' (v : ℝ) : cutoff K v • P (g - X.drift Y μ T c f v) =
        cutoff K v • P g - P (∫ p, M v p ∂μ) := by rw [he, map_smul, map_sub, smul_sub]
    simp only [he']
    rw [integral_sub ((integrable_cutoff hK).smul_const (P g)) (P.integrable_comp hi),
      integral_smul_const, integral_cutoff hK, one_smul, hz, sub_zero]
  change ‖P g‖ ≤ _
  rw [← hid]
  exact norm_integral_cutoff_le hK h

end KLP.Spectral.Action
