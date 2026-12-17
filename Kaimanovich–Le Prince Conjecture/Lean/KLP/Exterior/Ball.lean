import KLP.Exterior.Chart

/-! Exact-dimensional upper bounds on the Haar mass of projective balls.
We average centers over a fixed compact lower-unipotent chart. -/
open KLP.Haar MeasureTheory Set
open scoped KLP.Haar.Borel ENNReal
noncomputable section
namespace KLP.Exterior

theorem root_card : Fintype.card (Root 7) = 21 := by decide

def flagBall (x : K) (r : ℝ) : Set K := {y | flagDist x y ≤ r}

theorem flagBall_closed (x : K) (r : ℝ) : IsClosed (flagBall x r) := by
  have h : Continuous (fun y : K => (x,y)) := continuous_const.prodMk continuous_id
  have ht := continuous_flagDist.comp h
  exact isClosed_le ht continuous_const

theorem flagBall_measure (x y : K) (r : ℝ) :
    rotationHaar 7 (flagBall x r) = rotationHaar 7 (flagBall y r) := by
  have he : flagBall x r = (fun z => y*x⁻¹*z) ⁻¹' flagBall y r := by
    ext z
    change flagDist x z ≤ r ↔ flagDist y (y*x⁻¹*z) ≤ r
    have ht := flagDist_mul_left (y*x⁻¹) x z
    rw [inv_mul_cancel_right] at ht
    rw [ht]
  rw [he,measure_preimage_mul]

private def cube : Set (NCoords 7) := Icc 0 1

private theorem cube_measure : volume cube = 1 := by
  simp [cube,Real.volume_Icc_pi]

private theorem continuous_lower : Continuous lower := by
  have hv : Continuous (fun v : NCoords 7 => (unipotent v).val) :=
    continuous_subtype_val.comp (continuous_unipotent 7)
  have h : Continuous (fun v : NCoords 7 => (unipotent v).val.val) :=
    continuous_subtype_val.comp hv
  exact h.matrix_transpose.subtype_mk _

private def lowerFlag (v : NCoords 7) := act (lower v) 1

private theorem continuous_lowerFlag : Continuous lowerFlag := by
  have h := (continuous_kPart 7).comp continuous_lower
  change Continuous (fun v : NCoords 7 => kPart (lower v * (1:K).val))
  simp only [Subgroup.coe_one,mul_one]
  exact h

private theorem uniform_lower_bound :
    ∃ b : ℝ, ∀ v ∈ cube, ∀ i, sigma (lower v) 1 i ≤ b := by
  have hc : IsCompact cube := isCompact_Icc
  obtain ⟨b,hb⟩ := (hc.image ((continuous_kappa.comp continuous_lower).norm)).bddAbove
  refine ⟨b,fun v hv i => (sigma_le_kappa _ _ _).trans ?_⟩
  exact (le_abs_self _).trans ((norm_le_pi_norm _ _).trans (hb ⟨v,hv,rfl⟩))

private theorem cube_fiber (b : ℝ) (hb : ∀ v ∈ cube, ∀ i, sigma (lower v) 1 i ≤ b)
    (x : K) (r : ℝ) (hr : 0 ≤ r) :
    (volume.restrict cube) {v | flagDist (lowerFlag v) x ≤ r} ≤
      ENNReal.ofReal ((2 * (Real.exp (b+b) * (r+r))) ^ 21) := by
  have hc : Continuous (fun v : NCoords 7 => (lowerFlag v,x)) :=
    continuous_lowerFlag.prodMk continuous_const
  have ht := continuous_flagDist.comp hc
  have hmeas : MeasurableSet {v | flagDist (lowerFlag v) x ≤ r} :=
    (isClosed_le ht continuous_const).measurableSet
  rw [Measure.restrict_apply hmeas]
  let F := {v | flagDist (lowerFlag v) x ≤ r} ∩ cube
  rcases F.eq_empty_or_nonempty with he|⟨z,hz⟩
  · change volume F ≤ _
    rw [he,measure_empty]
    exact bot_le
  · let R := Real.exp (b+b) * (r+r)
    have hR : 0 ≤ R := mul_nonneg (Real.exp_pos _).le (add_nonneg hr hr)
    have hi : F ⊆ Metric.closedBall z R := by
      intro v hv
      rw [Metric.mem_closedBall,dist_eq_norm]
      refine (lower_control (hb v hv.2) (hb z hz.2)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hd := flagDist_triangle (lowerFlag v) x (lowerFlag z)
      rw [flagDist_symm x] at hd
      exact hd.trans (add_le_add hv.1 hz.1)
    refine (measure_mono hi).trans_eq ?_
    rw [Real.volume_pi_closedBall z hR,root_card]

private theorem proximity_measurable (r : ℝ) :
    MeasurableSet {p : NCoords 7 × K | flagDist (lowerFlag p.1) p.2 ≤ r} := by
  have hc : Continuous (fun p : NCoords 7 × K => (lowerFlag p.1,p.2)) :=
    (continuous_lowerFlag.comp continuous_fst).prodMk continuous_snd
  have ht := continuous_flagDist.comp hc
  exact (isClosed_le ht continuous_const).measurableSet

private theorem averaged_ball (x : K) (r : ℝ) :
    rotationHaar 7 (flagBall x r) = ∫⁻ y,
      (volume.restrict cube) {v | flagDist (lowerFlag v) y ≤ r} ∂rotationHaar 7 := by
  let μ := volume.restrict cube
  let ν := rotationHaar 7
  let S := {p : NCoords 7 × K | flagDist (lowerFlag p.1) p.2 ≤ r}
  have hs : MeasurableSet S := proximity_measurable r
  calc
    _ = ∫⁻ _ : NCoords 7, ν (flagBall x r) ∂μ := by
      rw [lintegral_const, show μ univ = 1 by rw [show μ = volume.restrict cube from rfl,
        Measure.restrict_apply_univ,cube_measure],mul_one]
    _ = μ.prod ν S := by
      rw [Measure.prod_apply hs]
      exact lintegral_congr fun v => flagBall_measure x (lowerFlag v) r
    _ = _ := Measure.prod_apply_symm hs

/-- The dimension is exactly the number of strictly upper entries. The proof
uses only a compact chart and the left invariance of the projective distance. -/
theorem flagBall_bound : ∃ C : ℝ, 0 < C ∧ ∀ (x : K) (r : ℝ), 0 ≤ r →
    rotationHaar 7 (flagBall x r) ≤ ENNReal.ofReal (C * r ^ 21) := by
  obtain ⟨b,hb⟩ := uniform_lower_bound
  refine ⟨(4 * Real.exp (b+b))^21, by positivity, fun x r hr => ?_⟩
  rw [averaged_ball x r]
  refine (lintegral_mono (μ := rotationHaar 7)
    (g := fun _ => ENNReal.ofReal ((2 * (Real.exp (b+b) * (r+r))) ^ 21))
    (fun y => cube_fiber b hb y r hr)).trans_eq ?_
  rw [lintegral_const,rotationHaar_univ,mul_one, ← mul_pow]
  congr 2
  ring

theorem flagBall_bound_real : ∃ C : ℝ, 0 < C ∧ ∀ (x : K) (r : ℝ), 0 ≤ r →
    (rotationHaar 7 (flagBall x r)).toReal ≤ C * r ^ 21 := by
  obtain ⟨C,hC,h⟩ := flagBall_bound
  exact ⟨C,hC,fun x r hr => (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (h x r hr)).trans_eq (ENNReal.toReal_ofReal (by positivity))⟩

end KLP.Exterior
