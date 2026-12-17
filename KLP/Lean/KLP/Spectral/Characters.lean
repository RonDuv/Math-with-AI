import KLP.Spectral.Measure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Density of ordinary exponential characters in L² of any finite measure. -/

noncomputable section
open MeasureTheory Filter FourierTransform BoundedContinuousFunction
open scoped Topology ComplexInnerProductSpace ComplexConjugate Real ENNReal SchwartzMap

namespace KLP.Spectral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ]

def character (t : V) : Lp ℂ 2 μ := BoundedContinuousFunction.toLp 2 μ ℂ (innerProbChar t)

theorem character_ae (t : V) :
    ∀ᵐ ξ ∂μ, character μ t ξ = Complex.exp (inner ℝ ξ t * Complex.I) :=
  BoundedContinuousFunction.coeFn_toLp 2 μ ℂ (innerProbChar t)

theorem inner_character (s t : V) :
    ⟪character μ s, character μ t⟫ = charFun μ (t - s) := by
  rw [L2.inner_def, charFun_apply]
  apply integral_congr_ae
  filter_upwards [character_ae μ s, character_ae μ t] with ξ hs ht
  rw [hs, ht, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

/-- Multiplication by a character on the model Hilbert space. -/
def modulation (t : V) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2
    (BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar t))

theorem modulation_ae (t : V) (f : Lp ℂ 2 μ) :
    ∀ᵐ ξ ∂μ, modulation μ t f ξ = Complex.exp (inner ℝ ξ t * Complex.I) * f ξ := by
  let g := BoundedContinuousFunction.toLp ∞ μ ℂ (innerProbChar t)
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) g f,
    BoundedContinuousFunction.coeFn_toLp ∞ μ ℂ (innerProbChar t)] with ξ hg hξ
  change (ContinuousLinearMap.mul ℂ ℂ).holder 2 g f ξ = _
  change g ξ = _ at hξ
  rw [hg, hξ]
  rfl

theorem modulation_character (s t : V) :
    modulation μ s (character μ t) = character μ (s+t) := by
  apply Lp.ext
  filter_upwards [modulation_ae μ s (character μ t), character_ae μ t, character_ae μ (s+t)]
    with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem integral_vanish {f : Lp ℂ 2 μ} (hf : ∀ t, ⟪character μ t, f⟫ = 0) (x : V) :
    VectorFourier.fourierIntegral 𝐞 μ (-(innerₗ V).flip) (f : V → ℂ) x = 0 := by
  have h := hf ((-(2 * π)) • x)
  rw [L2.inner_def] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [character_ae μ ((-(2 * π)) • x)] with ξ hξ
  rw [hξ, RCLike.inner_apply, ← Complex.exp_conj, Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply, mul_comm (f ξ)]
  simp only [LinearMap.neg_apply, LinearMap.flip_apply, innerₗ_apply_apply, neg_neg,
    real_inner_smul_right, real_inner_comm ξ x]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

variable [FiniteDimensional ℝ V]

private theorem orthogonal_character_zero {f : Lp ℂ 2 μ}
    (hf : ∀ t, ⟪character μ t, f⟫ = 0) : f = 0 := by
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  let P := fun g : Lp ℂ 2 μ ↦ ⟪g, f⟫ = 0
  apply DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (E := V) (F := ℂ) (μ := μ) (p := 2)
      ENNReal.ofNat_ne_top) f
  · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  intro g
  have hi : Integrable (f : V → ℂ) μ := (Lp.memLp f).integrable (by norm_num)
  let g₀ : 𝓢(V, ℂ) := 𝓕⁻ g
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
    (L := innerₗ V) Real.continuous_fourierChar continuous_inner
    (g₀.integrable (μ := volume)) hi
  change (∫ ξ, ⟪𝓕 (g₀ : V → ℂ) ξ, f ξ⟫ ∂μ) =
    ∫ x, ⟪g₀ x, VectorFourier.fourierIntegral 𝐞 μ (-(innerₗ V).flip) (f : V → ℂ) x⟫ at h
  rw [← SchwartzMap.fourier_coe, show 𝓕 g₀ = g by simp [g₀]] at h
  simp only [integral_vanish μ hf, inner_zero_right, integral_zero] at h
  change ⟪g.toLp 2 μ, f⟫ = 0
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans h
  filter_upwards [g.coeFn_toLp 2 μ] with ξ hξ using by rw [hξ]

/-- Finite linear combinations of the characters are dense, even for singular measures. -/
theorem dense_characters :
    DenseRange (Finsupp.linearCombination ℂ (character μ)) := by
  let T := Finsupp.linearCombination ℂ (character μ)
  change Dense ((LinearMap.range T : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  refine orthogonal_character_zero μ fun t ↦ hf (character μ t) ?_
  exact ⟨Finsupp.single t 1, by simp [T]⟩

end KLP.Spectral
