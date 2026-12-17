import KLP.Sampling.Change
import KLP.Sampling.Potential

/-! Averaging the potential over diagonal translations of unit volume. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory Metric Set
open scoped KLP.Haar.Borel ENNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Sampling

variable {Γ : Subgroup (G 7)} [CompactSpace (Z Γ)]
  {i : Fin 7} (hi : i ≠ 0) (F : C(Z Γ, ℂ))

def enlarged (b T : ℝ) := potential hi F (b+shiftCost) (-4) (T+4)

theorem continuous_enlarged (b T : ℝ) : Continuous (enlarged hi F b T) :=
  continuous_potential hi F _ _ _

theorem enlarged_nonneg (b T : ℝ) (z : Z Γ) : 0 ≤ enlarged hi F b T z :=
  potential_nonneg _ _ _ _ _ _

theorem band_shift (p : positive 7) (z : Z Γ) {t : Weight 7} (ht : ‖t‖ ≤ 1) (T : ℝ) :
    (∫ s in Icc 0 T, ‖terminal hi F p s z‖^2) ≤
      ∫ s in Icc (-4) (T+4), ‖terminal hi F ((a t)⁻¹ * p) s (zAct z (a t).val)‖^2 := by
  simp_rw [terminal_covariance hi F p _ z t]
  have hc := (continuous_terminal_sq_at hi F (zAct z (a t).val)).comp
    ((continuous_const (y := (a t)⁻¹*p)).prodMk continuous_id)
  refine real_shift_le (logRatio i t) _ hc (fun _ => sq_nonneg _) isCompact_Icc ?_
  intro s hs
  have h := abs_le.mp (logRatio_le ht i)
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem diagonal_shift (b T : ℝ) (z : Z Γ) {t : Weight 7} (ht : ‖t‖ ≤ 1) :
    V hi F b T z ≤ Real.exp 12 * enlarged hi F b T (zAct z (a t).val) := by
  let y := zAct z (a t).val
  let f (q : positive 7) := ∫ s in Icc (-4) (T+4), ‖terminal hi F q s y‖^2
  have hc : Continuous f := continuous_band hi F y _ _
  have hn (q : positive 7) : 0 ≤ f q := integral_nonneg fun _ => sq_nonneg _
  have hm := hc.comp (continuous_const_mul (a t)⁻¹)
  calc
    _ ≤ ∫ p in pRegion b, f ((a t)⁻¹ * p) ∂rightP 7 :=
      setIntegral_mono_on ((continuous_band hi F z 0 T).continuousOn.integrableOn_compact
        (pRegion_compact b)) (hm.continuousOn.integrableOn_compact (pRegion_compact b))
          (pRegion_measurable _) fun p _ => band_shift hi F p z ht T
    _ ≤ Real.exp (-delta (weight (a t)⁻¹)) * ∫ q in pRegion (b+shiftCost), f q ∂rightP 7 :=
      leftP_shift_le _ f hc hn (pRegion_compact _) fun _ hp => shifted_region ht hp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (enlarged_nonneg hi F _ _ _)
      rw [weight_inv,weight_a,delta_neg,neg_neg,Real.exp_le_exp]
      linarith [delta_abs_le t,le_abs_self (delta t)]

def thickness := closedBall (0:Weight 7) (1/2)

theorem thickness_compact : IsCompact thickness := isCompact_closedBall _ _

theorem thickness_norm {t : Weight 7} (h : t ∈ thickness) : ‖t‖ ≤ 1 := by
  rw [thickness, mem_closedBall,dist_zero_right] at h
  linarith

theorem integral_thickness_const (c : ℝ) : (∫ _ in thickness, c) = c := by
  rw [thickness,setIntegral_const,measureReal_def,Real.volume_pi_closedBall _
    (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

end KLP.Sampling
