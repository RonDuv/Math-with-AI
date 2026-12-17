import KLP.Scalar.Dual
import KLP.Scalar.Gaussian

/-! Integrated estimate for precisely the tilted density in Haar coordinates. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Renewal MeasureTheory Filter
open scoped KLP.Haar.Borel ENNReal QuotientGroup
noncomputable section
namespace KLP.Scalar

variable {R L C : ℝ} {Γ : Subgroup (G 7)} {w : Walk Γ R L}

theorem continuous_phase {X : Type} [TopologicalSpace X] (L : ℝ) {θ t : X → Weight 7}
    (hθ : Continuous θ) (ht : Continuous t) :
    Continuous (fun x => phase L (θ x) (t x)) := by
  simp only [phase_apply]
  apply continuous_const.mul
  apply Complex.continuous_ofReal.comp
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp hθ).mul ((continuous_apply i).comp ht)

theorem continuous_tilt_joint (L : ℝ) (g : G 7) :
    Continuous (fun x : Weight 7 × K => tilt (phase L x.1) (outputP g x.2)) := by
  have ht : Continuous (fun x : Weight 7 × K => weight (outputP g x.2)) :=
    (continuous_weight 7).comp ((continuous_outputP g).comp continuous_snd)
  have he := continuous_phase L continuous_fst ht
  exact Complex.continuous_exp.comp he

theorem continuous_forward_joint (w : Walk Γ R L) (n : ℕ) :
    Continuous (fun x : Weight 7 × K =>
      (tiltedTransfer (tilt (phase L x.1)) w.S w.p)^[n] (fun _ => 1) x.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply', tiltedTransfer, tiltedPush]
    apply continuous_finsetSum
    intro g _
    have h1 := Complex.continuous_ofReal.comp (continuous_jacobian_real g)
    have ha : Continuous (fun x : Weight 7 × K => (x.1,act g⁻¹ x.2)) :=
      continuous_fst.prodMk ((continuous_act g⁻¹).comp continuous_snd)
    have hf := ih.comp ha
    exact continuous_const.mul (((h1.comp continuous_snd).mul (continuous_tilt_joint L g)).mul hf)

theorem continuous_omega (w : Walk Γ R L) (n : ℕ) : Continuous (omega w n) := by
  let F (θ : Weight 7) := (tiltedTransfer (tilt (phase L θ)) w.S w.p)^[n] (fun _ => 1)
  have he : Continuous F.uncurry := continuous_forward_joint w n
  have h := continuous_parametric_integral_of_continuous (μ := rotationHaar 7) (f := F)
    he isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

theorem integrable_omega_sq (w : Walk Γ R L) (n : ℕ) (δ : ℝ) :
    Integrable (fun θ => ‖omega w n θ‖^2)
      (volume.restrict (Metric.closedBall (0 : Weight 7) δ)) :=
  ((continuous_omega w n).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

variable [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]

theorem omega_integral (h : Prepared w C) (n : ℕ) {δ : ℝ} (hδ : δ ≤ 1) :
    (∫ θ in Metric.closedBall (0 : Weight 7) δ, ‖omega w n θ‖^2) ≤
      (gaussianCost (gap C) * decay n)^2 :=
  integral_gaussian_bound (gap_pos h.estimates.pos) hδ n _ (continuous_omega w n)
    (fun _ hθ => omega_decay h hθ n)

theorem eventually_omega_integral {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (w : Walk Γ R (c*R)), Bounds w C → ∀ (n : ℕ) (δ : ℝ), δ ≤ 1 →
        (∫ θ in Metric.closedBall (0 : Weight 7) δ, ‖omega w n θ‖^2) ≤ (B * decay n)^2 := by
  refine ⟨gaussianCost (gap C),gaussianCost_pos (gap_pos hC),?_⟩
  filter_upwards [eventually_prepared hC hc] with R hR
  exact fun w hw n _ hδ => omega_integral (hR w hw) n hδ

end KLP.Scalar
