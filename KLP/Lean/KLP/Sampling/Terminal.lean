import KLP.Haar.Amplitude
import KLP.Spectral.Quotient
import KLP.Spectral.Cutoff

/-! Continuous representatives for root convolutions and exact diagonal covariance. -/

open KLP.Haar KLP.Spectral MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Sampling

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {i : Fin 7} (hi : i ≠ 0) (F : C(Z Γ, ℂ))

def wave (p : positive 7) (s t : ℝ) : C(Z Γ, ℂ) :=
  kernel t • rightShiftZ (root hi (t / Real.exp s) * p.val) F

omit [DiscreteTopology Γ] in
theorem wave_le (p : positive 7) (s t : ℝ) : ‖wave hi F p s t‖ ≤ ‖kernel t‖ * ‖F‖ := by
  rw [wave, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun z => F.norm_coe_le_norm _

omit [DiscreteTopology Γ] in
theorem integrable_wave (p : positive 7) (s : ℝ) : Integrable (wave hi F p s) := by
  have h : Continuous (wave hi F p s) :=
    kernel.continuous.smul ((continuous_rightShiftZ F).comp
      (((root_continuous hi).comp (continuous_id.div_const _)).mul continuous_const))
  exact (kernel.integrable.norm.mul_const ‖F‖).mono' h.aestronglyMeasurable
    (.of_forall (wave_le hi F p s))

/-- A root convolution at log bandwidth s, followed in the argument by p. -/
def terminal (p : positive 7) (s : ℝ) : C(Z Γ, ℂ) := ∫ t : ℝ, wave hi F p s t

omit [DiscreteTopology Γ] in
theorem terminal_eval (p : positive 7) (s : ℝ) (z : Z Γ) :
    terminal hi F p s z = ∫ t : ℝ, kernel t * F (zAct z (root hi (t/Real.exp s) * p.val)) := by
  rw [terminal, ContinuousMap.integral_apply (integrable_wave hi F p s)]
  rfl

omit [DiscreteTopology Γ] in
theorem continuous_terminal :
    Continuous (fun x : positive 7 × ℝ => terminal hi F x.1 x.2) := by
  refine continuous_of_dominated (F := fun x : positive 7 × ℝ => wave hi F x.1 x.2)
    (fun x => (integrable_wave hi F x.1 x.2).aestronglyMeasurable)
    (fun x => .of_forall (wave_le hi F x.1 x.2))
    (kernel.integrable.norm.mul_const ‖F‖) (.of_forall fun t => ?_)
  have h₁ : Continuous (fun x : positive 7 × ℝ => t / Real.exp x.2) :=
    continuous_const.div continuous_snd.rexp (fun _ => (Real.exp_pos _).ne')
  have h₂ := ((root_continuous hi).comp h₁).mul (continuous_subtype_val.comp continuous_fst)
  exact (continuous_const (y := kernel t)).smul ((continuous_rightShiftZ F).comp h₂)

theorem terminal_asL2 (p : positive 7) (s : ℝ) :
    asL2 Γ (terminal hi F p s) =
      ((quotient Γ).rootAct hi).average (cutoff (Real.exp s)) (translate Γ p.val (asL2 Γ F)) := by
  rw [terminal, ← (asL2 Γ).integral_comp_comm (integrable_wave hi F p s)]
  conv_lhs => rw [← rescale_integral _ (Real.exp_pos s)]
  rw [Action.average]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [wave, mul_div_cancel_left₀ _ (Real.exp_pos s).ne', map_smul,
    ← translate_asL2, translate_mul, SLRep.rootAct_apply, quotient_act, cutoff]
  rw [← smul_assoc, Complex.real_smul]

theorem integral_terminal_sq (p : positive 7) (s : ℝ) :
    (∫ z, ‖terminal hi F p s z‖^2 ∂dz Γ) =
      ‖((quotient Γ).rootAct hi).average (cutoff (Real.exp s)) (translate Γ p.val (asL2 Γ F))‖^2 := by
  rw [← norm_sq_asL2, terminal_asL2]

def logRatio (i : Fin 7) (t : Weight 7) := height t i - height t 0

theorem root_scale (u s : ℝ) (t : Weight 7) :
    root hi (u / Real.exp s) * (a t).val =
      (a t).val * root hi (u / Real.exp (s + logRatio i t)) := by
  refine root_diagonal hi _ _ (a_val t) ?_
  rw [logRatio, Real.exp_add, Real.exp_sub]
  field_simp

omit [DiscreteTopology Γ] in
theorem terminal_covariance (p : positive 7) (s : ℝ) (z : Z Γ) (t : Weight 7) :
    terminal hi F p s z =
      terminal hi F ((a t)⁻¹*p) (s + logRatio i t) (zAct z (a t).val) := by
  rw [terminal_eval,terminal_eval]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change kernel u * _ = kernel u * F (zAct (zAct z (a t).val)
    (root hi _ * ((a t).val⁻¹*p.val)))
  rw [← zAct_mul, ← mul_assoc, ← root_scale hi, mul_assoc, mul_inv_cancel_left]

end KLP.Sampling
