import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Prod

/-! The two free coordinates in the leading triangular block.
The map (a,u) ↦ (log a, a u) preserves Lebesgue measure on a > 0. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace KLP.Returns

def logPair (x : ℝ × ℝ) : ℝ × ℝ := (Real.log x.1, x.1*x.2)

private theorem exp_subst (g : ℝ → ℝ≥0∞) :
    (∫⁻ a in Ioi (0:ℝ), g a) =
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) * g (Real.exp t) := by
  rw [← Real.range_exp, ← image_univ]
  simpa using lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn g

private theorem scale_subst (g : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    (∫⁻ y, g y) = ENNReal.ofReal a * ∫⁻ u, g (a*u) := by
  have hd (u : ℝ) : HasDerivAt (fun x ↦ a*x) a u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul a
  have hs : Function.Surjective (fun u : ℝ ↦ a*u) :=
    fun y ↦ ⟨y/a, mul_div_cancel₀ _ ha.ne'⟩
  have hi : Function.Injective (fun u : ℝ ↦ a*u) := fun _ _ h ↦ mul_left_cancel₀ ha.ne' h
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun u _ ↦ (hd u).hasDerivWithinAt) hi.injOn g
  rw [image_univ, hs.range_eq, setLIntegral_univ, setLIntegral_univ] at h
  simp only [abs_of_pos ha] at h
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact h

theorem logPair_preserving :
    MeasurePreserving logPair ((volume.restrict (Ioi (0:ℝ))).prod volume)
      ((volume : Measure ℝ).prod volume) := by
  have hm : Measurable logPair :=
    (Real.measurable_log.comp measurable_fst).prodMk (measurable_fst.mul measurable_snd)
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hm, lintegral_prod (fun x ↦ f (logPair x)) (hf.comp hm).aemeasurable,
    lintegral_prod f hf.aemeasurable, exp_subst]
  apply lintegral_congr
  intro t
  simpa only [logPair, Real.log_exp] using (scale_subst (fun y ↦ f (t,y)) (Real.exp_pos t)).symm

/-- Exchange the middle coordinates of a product of two pairs. -/
theorem preserving_middle {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving (fun x : (A × B) × (C × D) ↦ ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (ρ.prod σ)
  have h₂ := (measurePreserving_prodAssoc ν ρ σ).symm
  have h₃ := (Measure.measurePreserving_swap (μ := ν) (ν := ρ)).prod (MeasurePreserving.id σ)
  have h₄ := measurePreserving_prodAssoc ρ ν σ
  have h₅ := (measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm
  exact h₅.comp (((MeasurePreserving.id μ).prod (h₄.comp (h₃.comp h₂))).comp h₁)

end KLP.Returns
