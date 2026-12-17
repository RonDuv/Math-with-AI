import KLP.Spectral.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Fourier calculus for averages of a unitary action against an integrable kernel.
All frequencies used by the action are in radians. -/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped Topology ComplexInnerProductSpace ComplexConjugate Real ENNReal

namespace KLP.Spectral

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The scalar response to an average of positive translates. -/
def symbol (k : V → ℂ) (ξ : V) : ℂ :=
  VectorFourier.fourierIntegral Real.probChar volume (-(innerₗ V)) k ξ

theorem symbol_apply (k : V → ℂ) (ξ : V) :
    symbol k ξ = ∫ t, Complex.exp (inner ℝ t ξ * Complex.I) * k t := by
  simp only [symbol, VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply_apply,
    neg_neg, Circle.smul_def, Real.probChar_apply, smul_eq_mul]

theorem symbol_fourier (k : V → ℂ) (ξ : V) :
    symbol k ξ = 𝓕 k ((-(2*π)⁻¹) • ξ) := by
  rw [symbol_apply, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with t
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right]
  have h : 2 * π * -(-(2*π)⁻¹ * inner ℝ t ξ) = inner ℝ t ξ := by
    rw [neg_mul, neg_neg, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h]

theorem symbol_continuous {k : V → ℂ} (hk : Integrable k) : Continuous (symbol k) :=
  VectorFourier.fourierIntegral_continuous (L := -(innerₗ V)) Real.continuous_probChar
    continuous_inner.neg hk

theorem norm_symbol_le (k : V → ℂ) (ξ : V) :
    ‖symbol k ξ‖ ≤ ∫ t, ‖k t‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem symbol_memLp (μ : Measure V) [IsFiniteMeasure μ] {k : V → ℂ} (hk : Integrable k) :
    MemLp (symbol k) 2 μ := by
  apply (memLp_const (∫ t, ‖k t‖)).of_le (symbol_continuous hk).aestronglyMeasurable
  exact ae_of_all _ fun ξ ↦ (norm_symbol_le _ _).trans (Real.le_norm_self _)

omit [FiniteDimensional ℝ V] in
private theorem dual_character (μ : Measure V) [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) (t : V) :
    VectorFourier.fourierIntegral Real.probChar μ (-(-(innerₗ V)).flip) (f : V → ℂ) t =
      ⟪character μ t, f⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [character_ae μ t] with ξ hξ
  rw [hξ, RCLike.inner_apply, ← Complex.exp_conj, Circle.smul_def, smul_eq_mul,
    Real.probChar_apply, mul_comm (f ξ)]
  simp [real_inner_comm ξ t]

private theorem symbol_inner (μ : Measure V) [IsFiniteMeasure μ]
    {k : V → ℂ} (hk : Integrable k) (f : Lp ℂ 2 μ) :
    ⟪(symbol_memLp μ hk).toLp _, f⟫ = ∫ t, ⟪k t, ⟪character μ t, f⟫⟫ := by
  have hi : Integrable (f : V → ℂ) μ := (Lp.memLp f).integrable (by norm_num)
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
    (L := -(innerₗ V)) Real.continuous_probChar continuous_inner.neg hk hi
  change (∫ ξ, ⟪symbol k ξ, f ξ⟫ ∂μ) =
    ∫ t, ⟪k t, VectorFourier.fourierIntegral Real.probChar μ (-(-(innerₗ V)).flip)
      (f : V → ℂ) t⟫ at h
  simp only [dual_character μ f] at h
  rw [L2.inner_def, ← h]
  apply integral_congr_ae
  filter_upwards [(symbol_memLp μ hk).coeFn_toLp] with ξ hξ using by rw [hξ]

namespace Action
variable (U : Action V H) {k : V → ℂ}

omit [CompleteSpace H] in
theorem integrable_smul_act (hk : Integrable k) (x : H) :
    Integrable (fun t ↦ k t • U.act t x) := by
  refine (hk.norm.mul_const ‖x‖).mono' (hk.1.fun_smul (U.strong x).aestronglyMeasurable) ?_
  exact ae_of_all _ fun t ↦ by simp [norm_smul]

/-- An average first in the acting group. The representation need only be strongly continuous. -/
def average (k : V → ℂ) (x : H) : H := ∫ t, k t • U.act t x

theorem average_eq_cyclic (hk : Integrable k) (x : H) :
    U.average k x = U.cyclic x ((symbol_memLp (U.law x) hk).toLp _) := by
  let J := (U.cyclic x).toContinuousLinearMap
  apply ext_inner_right ℂ
  intro y
  change ⟪∫ t, k t • U.act t x, y⟫ = ⟪J _, y⟫
  rw [← J.adjoint_inner_right, symbol_inner (U.law x) hk, ← inner_conj_symm _ y,
    ← integral_inner (U.integrable_smul_act hk x), ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  rw [inner_conj_symm, J.adjoint_inner_right, RCLike.inner_apply, inner_smul_left]
  change _ = ⟪U.cyclic x (character (U.law x) t), y⟫ * _
  rw [cyclic_character, mul_comm]

theorem norm_average_sq (hk : Integrable k) (x : H) :
    ‖U.average k x‖ ^ 2 = ∫ ξ, ‖symbol k ξ‖ ^ 2 ∂U.law x := by
  rw [U.average_eq_cyclic hk, LinearIsometry.norm_map]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  have h : ∀ z : Lp ℂ 2 (U.law x), (‖z‖ : ℂ) ^ 2 = ⟪z, z⟫ :=
    fun z ↦ (inner_self_eq_norm_sq_to_K z).symm
  rw [h, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(symbol_memLp (U.law x) hk).coeFn_toLp] with ξ hξ
  rw [hξ, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem proj_average {s : Set V} (hs : MeasurableSet s) (hk : Integrable k) (x : H) :
    U.proj hs (U.average k x) = U.average k (U.proj hs x) := by
  rw [average, average, ← (U.proj hs).integral_comp_comm (U.integrable_smul_act hk x)]
  simp only [map_smul, U.proj_act]

theorem norm_proj_average_sq {s : Set V} (hs : MeasurableSet s) (hk : Integrable k) (x : H) :
    ‖U.proj hs (U.average k x)‖ ^ 2 = ∫ ξ in s, ‖symbol k ξ‖ ^ 2 ∂U.law x := by
  rw [U.proj_average hs hk, U.norm_average_sq hk, U.law_proj]

end Action
end KLP.Spectral
