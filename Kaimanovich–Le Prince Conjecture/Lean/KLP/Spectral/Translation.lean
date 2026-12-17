import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Translation and modulation in the Hilbert-valued Plancherel theorem. -/

noncomputable section

open MeasureTheory Filter FourierTransform
open scoped Topology ComplexInnerProductSpace Real ENNReal SchwartzMap

namespace KLP.Spectral

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H]

/-- Positive translation of the argument of an L² function. -/
def shift (a : V) (f : Lp H 2 (volume : Measure V)) : Lp H 2 (volume : Measure V) :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right volume a) f

theorem shift_isometry (a : V) : Isometry (shift (H := H) a) :=
  Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume a)

theorem shift_ae (a : V) (f : Lp H 2 (volume : Measure V)) :
    ∀ᵐ x ∂(volume : Measure V), shift a f x = f (x + a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume a)

@[simp] theorem shift_zero (f : Lp H 2 (volume : Measure V)) : shift 0 f = f := by
  apply Lp.ext
  filter_upwards [shift_ae 0 f] with x hx using by simpa using hx

theorem continuous_shift (f : Lp H 2 (volume : Measure V)) :
    Continuous fun a : V ↦ shift a f := by
  let g : V → C(V, V) := fun a ↦ ⟨fun x ↦ x + a, by fun_prop⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (by
      change Continuous fun p : V × V ↦ p.2 + p.1
      fun_prop)
  exact Continuous.compMeasurePreservingLp (μ := volume) (ν := volume)
    (continuous_const (y := f)) hg (fun a ↦ measurePreserving_add_right volume a)
    ENNReal.ofNat_ne_top

variable [InnerProductSpace ℂ H]

private theorem memLp_modulation (a : V) (f : Lp H 2 (volume : Measure V)) :
    MemLp (fun x : V ↦ 𝐞 (inner ℝ a x) • f x) 2 volume := by
  apply (Lp.memLp f).of_le
  · simp only [Circle.smul_def]
    exact (Continuous.aestronglyMeasurable (by fun_prop :
      Continuous fun x : V ↦ (𝐞 (inner ℝ a x) : ℂ))).smul (Lp.aestronglyMeasurable f)
  exact ae_of_all _ fun x ↦ (Circle.norm_smul _ _).le

def modulate (a : V) (f : Lp H 2 (volume : Measure V)) : Lp H 2 (volume : Measure V) :=
  (memLp_modulation a f).toLp _

theorem modulate_ae (a : V) (f : Lp H 2 (volume : Measure V)) :
    ∀ᵐ x ∂(volume : Measure V), modulate a f x = 𝐞 (inner ℝ a x) • f x :=
  (memLp_modulation a f).coeFn_toLp

theorem isometry_modulate (a : V) :
    Isometry (modulate (H := H) a) := by
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  have he : ∀ᵐ x ∂(volume : Measure V),
      ‖(modulate a f - modulate a g) x‖ = ‖(f - g) x‖ := by
    filter_upwards [Lp.coeFn_sub (modulate a f) (modulate a g), modulate_ae a f,
      modulate_ae a g, Lp.coeFn_sub f g] with x h₁ h₂ h₃ h₄
    simp only [h₁, h₄, Pi.sub_apply, h₂, h₃, ← smul_sub, Circle.norm_smul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.ge))

theorem shift_schwartz (a : V) (f : 𝓢(V, H)) :
    shift a (f.toLp 2 volume) = (SchwartzMap.compSubConstCLM ℂ (-a) f).toLp 2 volume := by
  apply Lp.ext
  have h := (measurePreserving_add_right (volume : Measure V) a).quasiMeasurePreserving
  filter_upwards [shift_ae a (f.toLp 2 volume), h.ae_eq_comp (f.coeFn_toLp 2 volume),
    (SchwartzMap.compSubConstCLM ℂ (-a) f).coeFn_toLp 2 volume] with x h₁ h₂ h₃
  simp only [h₁, h₃, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  exact h₂

variable [CompleteSpace H]

/-- Plancherel carries a positive shift to a positive phase. -/
theorem fourier_shift (a : V) (f : Lp H 2 (volume : Measure V)) :
    𝓕 (shift a f) = modulate a (𝓕 f) := by
  let P := fun f : Lp H 2 (volume : Measure V) ↦ 𝓕 (shift a f) = modulate a (𝓕 f)
  apply DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (E := V) (F := H) (μ := volume) (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ V H).continuous.comp (shift_isometry a).continuous)
      ((isometry_modulate a).continuous.comp (Lp.fourierTransformₗᵢ V H).continuous)
  intro g
  change 𝓕 (shift a (g.toLp 2 volume)) = modulate a (𝓕 (g.toLp 2 volume))
  rw [shift_schwartz, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (SchwartzMap.compSubConstCLM ℂ (-a) g)).coeFn_toLp 2 volume,
    modulate_ae a ((𝓕 g).toLp 2 volume), (𝓕 g).coeFn_toLp 2 volume] with x h₁ h₂ h₃
  simp only [h₁, h₂, h₃, SchwartzMap.fourier_coe]
  have eq : ⇑(SchwartzMap.compSubConstCLM ℂ (-a) g) = g ∘ fun y ↦ y + a := by
    ext y
    simp [SchwartzMap.compSubConstCLM_apply]
  rw [eq]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume
    (innerₗ V) (g : V → H) a) x

end KLP.Spectral
