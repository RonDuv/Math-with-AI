import KLP.Spectral.Translation
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Joint scalar spectral measures of strongly continuous unitary actions of
finite-dimensional real inner product spaces. The construction uses translated windows,
the Hilbert-valued Fourier isometry and tightness of characteristic functions. -/

noncomputable section

open MeasureTheory Filter FourierTransform
open scoped Topology ComplexInnerProductSpace Real ENNReal

namespace KLP.Spectral

/-- A strongly continuous unitary representation, written additively on the parameter group. -/
structure Action (V H : Type*) [AddCommGroup V] [TopologicalSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  act : V → H ≃ₗᵢ[ℂ] H
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ s t x, act (s + t) x = act s (act t x)
  strong : ∀ x, Continuous fun t ↦ act t x

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_unit_window (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    ∃ f : Lp ℂ 2 (volume : Measure V), ‖f‖ = 1 := by
  have hfin : (volume : Measure V) (Metric.ball 0 1) ≠ ∞ := measure_ball_lt_top.ne
  let f := indicatorConstLp 2 measurableSet_ball hfin (1 : ℂ)
  have hp : 0 < volume.real (Metric.ball (0 : V) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' hfin
  have hf : 0 < ‖f‖ := by
    dsimp only [f]
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul]
    exact Real.rpow_pos_of_pos hp _
  refine ⟨‖f‖⁻¹ • f, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hf.ne']

/-- The law of the Fourier variable after rescaling by \(2π c\). -/
private def powerMeasure (c : ℝ) (f : Lp H 2 (volume : Measure V)) : Measure V :=
  (volume.withDensity fun ξ : V ↦ ENNReal.ofReal (‖(𝓕 f) ξ‖ ^ 2)).map
    (fun ξ ↦ (2 * π * c) • ξ)

private theorem charFun_powerMeasure (c : ℝ) (f : Lp H 2 (volume : Measure V)) (t : V) :
    charFun (powerMeasure c f) t = ⟪f, shift (c • t) f⟫ := by
  rw [← Lp.inner_fourier_eq f (shift (c • t) f), fourier_shift, L2.inner_def,
    charFun_apply, powerMeasure, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_withDensity_eq_integral_toReal_smul₀
    ((Lp.aestronglyMeasurable (𝓕 f)).norm.aemeasurable.pow_const 2).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [modulate_ae (c • t) (𝓕 f)] with ξ hξ
  rw [hξ, Circle.smul_def, inner_smul_right, inner_self_eq_norm_sq_to_K,
    Real.fourierChar_apply, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm t ξ]
  push_cast
  ring_nf
  exact mul_comm _ _

private theorem isProbability_powerMeasure (c : ℝ) (f : Lp H 2 (volume : Measure V)) (hf : ‖f‖ = 1) :
    IsProbabilityMeasure (powerMeasure c f) := by
  have h := charFun_powerMeasure c f 0
  have h' : (powerMeasure c f).real Set.univ = 1 := by
    simpa [inner_self_eq_norm_sq_to_K, hf] using h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h'⟩


namespace Action
variable (U : Action V H)

section Window
omit [CompleteSpace H]

private theorem memLp_window (b : Lp ℂ 2 (volume : Measure V)) (c : ℝ) {x : H} (hx : ‖x‖ = 1) :
    MemLp (fun s : V ↦ b s • U.act (c • s) x) 2 volume := by
  refine (Lp.memLp b).of_le ((Lp.aestronglyMeasurable b).smul
    (((U.strong x).comp (continuous_const.smul continuous_id)).aestronglyMeasurable)) ?_
  exact ae_of_all _ fun s ↦ by simp [norm_smul, hx]

private def window (b : Lp ℂ 2 (volume : Measure V)) (c : ℝ) {x : H} (hx : ‖x‖ = 1) :
    Lp H 2 (volume : Measure V) :=
  (U.memLp_window b c hx).toLp _

private theorem window_ae (b : Lp ℂ 2 (volume : Measure V)) (c : ℝ) {x : H} (hx : ‖x‖ = 1) :
    ∀ᵐ s ∂(volume : Measure V), U.window b c hx s = b s • U.act (c • s) x :=
  (U.memLp_window b c hx).coeFn_toLp

private theorem norm_window (b : Lp ℂ 2 (volume : Measure V)) (c : ℝ) {x : H} (hx : ‖x‖ = 1) :
    ‖U.window b c hx‖ = ‖b‖ := by
  have he : ∀ᵐ s ∂(volume : Measure V), ‖U.window b c hx s‖ = ‖b s‖ := by
    filter_upwards [U.window_ae b c hx] with s hs
    simp [hs, norm_smul, hx]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.ge))

private theorem inner_window_shift (b : Lp ℂ 2 (volume : Measure V)) (c : ℝ) {x : H} (hx : ‖x‖ = 1)
    (a : V) :
    ⟪U.window b c hx, shift a (U.window b c hx)⟫ =
      ⟪b, shift a b⟫ * ⟪x, U.act (c • a) x⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  have h := (measurePreserving_add_right (volume : Measure V) a).quasiMeasurePreserving
  filter_upwards [U.window_ae b c hx, shift_ae a (U.window b c hx),
    h.ae (U.window_ae b c hx), shift_ae a b] with s h₁ h₂ h₃ h₄
  change U.window b c hx (s+a) = _ at h₃
  rw [h₁, h₂, h₃, h₄, inner_smul_left, inner_smul_right, smul_add, U.add_act,
    LinearIsometryEquiv.inner_map_map, RCLike.inner_apply]
  ring


end Window

/-- Scalar form of the joint spectral theorem for all unit vectors. -/
theorem exists_probability {x : H} (hx : ‖x‖ = 1) :
    ∃ μ : ProbabilityMeasure V, ∀ t, charFun (μ : Measure V) t = ⟪x, U.act t x⟫ := by
  obtain ⟨b, hb⟩ := exists_unit_window V
  let c := fun n : ℕ ↦ (n : ℝ) + 1
  let f := fun n : ℕ ↦ U.window b (c n) hx
  let μ : ℕ → ProbabilityMeasure V := fun n ↦
    ⟨powerMeasure (c n)⁻¹ (f n), isProbability_powerMeasure _ _
      ((U.norm_window b (c n) hx).trans hb)⟩
  have hconv (t : V) : Tendsto (fun n ↦ charFun (μ n : Measure V) t)
      atTop (𝓝 ⟪x, U.act t x⟫) := by
    have hc : Tendsto c atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n ↦ (c n)⁻¹ • t) atTop (𝓝 (0 : V)) := by
      simpa using hc.inv_tendsto_atTop.smul_const t
    have hs := (continuous_shift b).continuousAt.tendsto.comp ht
    have h := ((tendsto_const_nhds (x := b)).inner (𝕜 := ℂ) hs).mul_const ⟪x, U.act t x⟫
    simp [inner_self_eq_norm_sq_to_K, hb] at h
    refine h.congr' (Eventually.of_forall fun n ↦ ?_)
    change _ = charFun (powerMeasure (c n)⁻¹ (U.window b (c n) hx)) t
    have hcn : c n ≠ 0 := by unfold c; positivity
    rw [charFun_powerMeasure, U.inner_window_shift, smul_inv_smul₀ hcn]
  have hcont : ContinuousAt (fun t ↦ ⟪x, U.act t x⟫) 0 :=
    (continuous_const.inner (𝕜 := ℂ) (U.strong x)).continuousAt
  have hT : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure V)) :=
    isTightMeasureSet_of_tendsto_charFun hcont hconv
  have hC : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using hT)
  obtain ⟨ν, _, φ, hφ, hν⟩ := hC.tendsto_subseq (x := μ)
    (fun n ↦ subset_closure (Set.mem_range_self n))
  exact ⟨ν, fun t ↦ tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t)
    ((hconv t).comp hφ.tendsto_atTop)⟩

end Action
end KLP.Spectral

