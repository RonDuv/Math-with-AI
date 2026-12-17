import KLP.Sampling.Terminal
import KLP.Shell.Profile

/-! Set integral changes for triangular translations and the logarithmic bandwidth. -/
open KLP.Haar KLP.Shell Set MeasureTheory
open scoped Pointwise KLP.Haar.Borel ENNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Sampling

theorem leftP_shift_le (p : positive 7) (f : positive 7 → ℝ) (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {S T : Set (positive 7)} (ht : IsCompact T)
    (hs : ∀ x ∈ S, p*x ∈ T) :
    (∫ x in S, f (p*x) ∂rightP 7) ≤
      Real.exp (-delta (weight p)) * ∫ x in T, f x ∂rightP 7 := by
  have hm : MeasurableEmbedding (p * ·) := (Homeomorph.mulLeft p).measurableEmbedding
  have he := hm.setIntegral_map (μ := rightP 7) f ((p * ·) '' S)
  rw [preimage_image_eq _ hm.injective, map_rightP_left, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul] at he
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact ht)
    (.of_forall hn) (image_subset_iff.mpr hs).eventuallySubset

theorem real_shift_le (x : ℝ) (f : ℝ → ℝ) (hc : Continuous f)
    (hn : ∀ y, 0 ≤ f y) {S T : Set ℝ} (ht : IsCompact T)
    (hs : ∀ y ∈ S, y+x ∈ T) :
    (∫ y in S, f (y+x)) ≤ ∫ y in T, f y := by
  have hm : MeasurableEmbedding (· + x) := (Homeomorph.addRight x).measurableEmbedding
  rw [← (measurePreserving_add_right volume x).setIntegral_image_emb hm]
  exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact ht)
    (.of_forall hn) (image_subset_iff.mpr hs).eventuallySubset

private theorem shift_average {U : Set (positive 7)} (hU : IsCompact U)
    (g : positive 7 → ℝ) (hg : Continuous g)
    (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ y, 0 ≤ f y) {I : Set ℝ} (hI : IsCompact I) :
    ∀ {A : ℝ}, (∀ t ∈ Icc (0:ℝ) 1, A ≤ ∫ u in U, I.indicator f (g u + t) ∂rightP 7) →
      A ≤ (rightP 7).real U * ∫ y in I, f y := by
  intro A hA
  have hi : Integrable (Function.uncurry (fun t u => I.indicator f (g u + t)))
      ((volume.restrict (Icc (0:ℝ) 1)).prod ((rightP 7).restrict U)) := by
    rw [Measure.prod_restrict]
    let w (x : ℝ × positive 7) := g x.2 + x.1
    have hw : Continuous w := (hg.comp continuous_snd).add continuous_fst
    have he : Function.uncurry (fun t u => I.indicator f (g u + t)) =
        (w ⁻¹' I).indicator (f ∘ w) := funext fun _ => (indicator_comp_right w).symm
    rw [he]
    exact ((hf.comp hw).continuousOn.integrableOn_compact (isCompact_Icc.prod hU)).indicator
      (hI.measurableSet.preimage hw.measurable)
  have hv : IntegrableOn f I := hf.continuousOn.integrableOn_compact hI
  have hj : Integrable (I.indicator f) := (integrable_indicator_iff hI.measurableSet).mpr hv
  have he : (∫ _ in Icc (0:ℝ) 1, A) = A := by
    simp [Real.volume_real_Icc]
  refine (he.symm.trans_le (setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
    hi.integral_prod_left measurableSet_Icc hA)).trans ?_
  dsimp only [Function.uncurry]
  rw [integral_integral_swap hi]
  rw [← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on hi.swap.integral_prod_left (integrableOn_const hU.measure_ne_top)
    hU.measurableSet fun u _ => ?_
  have hm : MeasurableEmbedding (g u + ·) := (Homeomorph.addLeft _).measurableEmbedding
  rw [← (measurePreserving_add_left volume (g u)).setIntegral_image_emb hm]
  exact (setIntegral_le_integral hj (.of_forall (indicator_nonneg (fun y _ => hn y)))).trans_eq
    (integral_indicator hI.measurableSet)

private def sourcePath (t : ℝ) := a (center (-t))

private theorem sourcePath_continuous : Continuous sourcePath := by
  refine (continuous_a 7).comp (continuous_pi fun j => ?_)
  exact continuous_const.mul continuous_id.neg

private theorem source_shift {i : Fin 7} (hi : i ≠ 0) (r : ℝ) (u : positive 7) (t : ℝ) :
    r - logRatio i (weight (u * sourcePath (t/i.val))) + t = r - logRatio i (weight u) := by
  have hi' : (i.val:ℝ) ≠ 0 := by exact_mod_cast (show i.val ≠ 0 from fun h => hi (Fin.ext h))
  simp only [sourcePath, weight_mul, weight_a,logRatio,height_add,center_height,Fin.val_zero,
    Nat.cast_zero]
  field_simp
  ring

theorem scale_push (U : Set (positive 7)) (hU : IsCompact U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {i : Fin 7} (_hi : i ≠ 0) (r : ℝ)
      (f : ℝ → ℝ), Continuous f → (∀ y, 0 ≤ f y) → ∀ {I : Set ℝ}, IsCompact I →
      (∀ u ∈ U, r - logRatio i (weight u) ∈ I) →
      (∫ u in U, f (r - logRatio i (weight u)) ∂rightP 7) ≤ C * ∫ y in I, f y := by
  let D := U * (sourcePath '' (Icc 0 1))
  have hD : IsCompact D := hU.mul (isCompact_Icc.image sourcePath_continuous)
  refine ⟨max 1 ((rightP 7).real D),le_max_left ..,?_⟩
  intro i hi r f hf hn I hI hs
  let g := fun u : positive 7 => r - logRatio i (weight u)
  have hg : Continuous g := continuous_const.sub
    (((continuous_height i).sub (continuous_height 0)).comp (continuous_weight 7))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (integral_nonneg hn))
  refine shift_average hD g hg f hf hn hI ?_
  intro t ht
  have h1 : (1:ℝ) ≤ i.val := by
    exact_mod_cast (show 1 ≤ i.val by by_contra! h; exact hi (Fin.ext (by omega)))
  have hd : t / i.val ∈ Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg ht.1 (zero_le_one.trans h1),
      (div_le_one (zero_lt_one.trans_le h1)).mpr (ht.2.trans h1)⟩
  let p := sourcePath (t/i.val)
  have hsub : (· * p) '' U ⊆ D := image_subset_iff.mpr fun u hu =>
    ⟨u,hu,p,⟨_,hd,rfl⟩,rfl⟩
  let j := fun u => I.indicator f (g u + t)
  have hj : IntegrableOn j D (rightP 7) := by
    have hgt := hg.add (continuous_const (y := t))
    have he : j = ((fun u => g u + t) ⁻¹' I).indicator (f ∘ (fun u => g u + t)) :=
      funext fun _ => (indicator_comp_right _).symm
    rw [he]
    exact ((hf.comp hgt).continuousOn.integrableOn_compact hD).indicator (hI.measurableSet.preimage hgt.measurable)
  have hn' (u : positive 7) : 0 ≤ j u := indicator_nonneg (fun y _ => hn y) _
  refine le_trans ?_ (setIntegral_mono_set hj (.of_forall hn') hsub.eventuallySubset)
  have he : MeasurableEmbedding (· * p) := (Homeomorph.mulRight p).measurableEmbedding
  rw [(measurePreserving_mul_right (rightP 7) p).setIntegral_image_emb he]
  refine le_of_eq (setIntegral_congr_fun hU.measurableSet fun u hu => ?_)
  change f _ = I.indicator f (r - logRatio i (weight (u * sourcePath (t/i.val))) + t)
  rw [source_shift hi,indicator_of_mem (hs u hu)]

end KLP.Sampling
