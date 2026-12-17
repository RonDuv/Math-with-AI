import KLP.Haar.Z
import KLP.Spectral.Mautner

/-! Almost-everywhere invariance on the finite-volume quotient implies essential
constancy. Fubini puts all but a Haar null set of group parameters over one point. -/
noncomputable section
open MeasureTheory Filter KLP.Haar
open scoped QuotientGroup KLP.Haar.Borel ComplexInnerProductSpace

namespace KLP.Spectral

variable {d : ℕ} (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]

/-- Pointwise invariance up to a null set depending on g suffices. -/
theorem ae_constant_of_zAct {f : Z Γ → ℂ} (hf : Measurable f)
    (h : ∀ g, ∀ᵐ z ∂dz Γ, f (zAct z g) = f z) :
    ∃ c : ℂ, ∀ᵐ z ∂dz Γ, f z = c := by
  let _ := haarG_haar Γ
  have hm : Measurable (fun p : G d × Z Γ ↦ zAct p.2 p.1) :=
    ((continuous_zAct Γ).comp continuous_swap).measurable
  have he : MeasurableSet {p : G d × Z Γ | f (zAct p.2 p.1) = f p.2} :=
    measurableSet_eq_fun (hf.comp hm) (hf.comp measurable_snd)
  have hall : ∀ᵐ z ∂dz Γ, ∀ᵐ g ∂haarG d, f (zAct z g) = f z :=
    (Measure.ae_ae_comm (p := fun g z ↦ f (zAct z g) = f z) he).mp (ae_of_all _ h)
  obtain ⟨z,hz⟩ := hall.exists
  obtain ⟨x,hx⟩ := invProj_surjective Γ z
  refine ⟨f z, ?_⟩
  have hg : ∀ᵐ g ∂haarG d, f (invProj Γ (x*g)) = f z := by
    simpa only [invProj_mul, hx] using hz
  have hs : MeasurableSet {g | f (invProj Γ g) = f z} :=
    measurableSet_eq_fun (hf.comp (invProj_measurable Γ)) measurable_const
  have hp := measurePreserving_mul_left (haarG d) x
  have hg' : ∀ᵐ g ∂haarG d, f (invProj Γ g) = f z := by
    have h' := (ae_map_iff hp.measurable.aemeasurable
      (p := fun g ↦ f (invProj Γ g) = f z) hs).mpr hg
    rw [hp.map_eq] at h'
    exact h'
  unfold dz
  apply Measure.ae_smul_measure
  rw [ae_map_iff (invProj_measurable Γ).aemeasurable (measurableSet_eq_fun hf measurable_const)]
  exact ae_restrict_of_ae hg'

theorem centered_of_zAct (R : SLRep d (Lp ℂ 2 (dz Γ)))
    (hR : ∀ (g : G d) f, ∀ᵐ z ∂dz Γ, R.act g f z = f (zAct z g))
    (f : Lp ℂ 2 (dz Γ)) (hf : ∫ z, f z ∂dz Γ = 0) : R.Centered f := by
  intro y hy
  have h : ∀ g, ∀ᵐ z ∂dz Γ, y (zAct z g) = y z := by
    intro g
    have h' := hR g y
    rw [hy g] at h'
    exact h'.mono fun _ he ↦ he.symm
  obtain ⟨c,hc⟩ := ae_constant_of_zAct Γ (Lp.stronglyMeasurable y).measurable h
  rw [L2.inner_def]
  calc
    _ = ∫ z, ⟪c,f z⟫ ∂dz Γ := by
      apply integral_congr_ae
      filter_upwards [hc] with z hz using by rw [hz]
    _ = 0 := by
      have hi := (Lp.memLp f).integrable (by norm_num)
      rw [integral_inner (𝕜 := ℂ) hi c, hf, inner_zero_right]

end KLP.Spectral
