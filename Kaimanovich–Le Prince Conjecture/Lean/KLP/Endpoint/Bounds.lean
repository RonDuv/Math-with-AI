import KLP.Endpoint.Measure
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Concrete sufficient estimates for the common modulus of absolute continuity. -/

open MeasureTheory Filter Topology
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace KLP.Endpoint

variable {X : Type*} [MeasurableSpace X]
variable {m : Measure X} {μ : ℕ → Measure X}

theorem Controls.of_sqrt {C : ℝ} (hm : m Set.univ ≠ ∞)
    (hμ : ∀ n, μ n Set.univ ≠ ∞)
    (hb : ∀ n A, MeasurableSet A → (μ n A).toReal ≤ C * Real.sqrt (m A).toReal) :
    Controls m μ (fun x => ENNReal.ofReal (C * Real.sqrt x.toReal)) := by
  refine ⟨hm, by simp, ?_, ?_⟩
  · exact ENNReal.tendsto_ofReal
      (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).sqrt).const_mul C)
  intro n A hA
  have hfin : μ n A ≠ ∞ :=
    ne_top_of_le_ne_top (hμ n) (measure_mono (Set.subset_univ _))
  exact (ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal (hb n A hA))

/-- Cauchy–Schwarz applied with the constant one on the restricted measure. -/
theorem setLIntegral_le_sqrt {f : X → ℝ≥0∞} (hf : AEMeasurable f m)
    {K : ℝ≥0∞} (hK : ∫⁻ x, f x ^ 2 ∂m ≤ K) (A : Set X) :
    ∫⁻ x in A, f x ∂m ≤ K ^ (1 / 2 : ℝ) * (m A) ^ (1 / 2 : ℝ) := by
  have hone : AEMeasurable (fun _ : X => (1 : ℝ≥0∞)) (m.restrict A) := aemeasurable_const
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (m.restrict A)
    Real.HolderConjugate.two_two hf.restrict hone
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, setLIntegral_one] at h
  exact h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow
    ((setLIntegral_le_lintegral A _).trans hK) (by positivity)) _)

/-- A common bound on the second moments of nonnegative densities gives the required
modulus. The constant `K` bounds the squared norm. -/
theorem Controls.of_lintegral_sq {K : ℝ≥0∞} (hm : m Set.univ ≠ ∞) (hK : K ≠ ∞)
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) m)
    (hd : ∀ n, μ n = m.withDensity (f n))
    (hsq : ∀ n, ∫⁻ x, f n x ^ 2 ∂m ≤ K) :
    Controls m μ (fun x => K ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
  · exact ((ENNReal.continuous_const_mul
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK)).comp
      ENNReal.continuous_rpow_const).continuousAt
  intro n A hA
  rw [hd, withDensity_apply _ hA]
  exact setLIntegral_le_sqrt (hf n) (hsq n) A

end KLP.Endpoint
