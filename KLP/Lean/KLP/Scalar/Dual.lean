import KLP.Scalar.Powers

/-! Exact transfer/primal duality and the real-frequency Gaussian envelope. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory
open scoped KLP.Haar.Borel ENNReal QuotientGroup
noncomputable section
namespace KLP.Scalar

variable {R L C : ℝ} {Γ : Subgroup (G 7)} {w : Walk Γ R L}

def omega (w : Walk Γ R L) (n : ℕ) (θ : Weight 7) : ℂ :=
  ∫ x, (tiltedTransfer (tilt (phase L θ)) w.S w.p)^[n] (fun _ => 1) x ∂rotationHaar 7

theorem continuous_osc (L : ℝ) (θ : Weight 7) (g : G 7) :
    Continuous (fun x => osc L θ x g) :=
  (continuous_tilt (phase L θ)).comp (continuous_cocycle g)

private theorem push_continuous (L : ℝ) (θ : Weight 7) (g : G 7) {f : K → ℂ}
    (hf : Continuous f) :
    Continuous (tiltedPush (tilt (phase L θ)) g f) :=
  ((Complex.continuous_ofReal.comp (continuous_jacobian_real g)).mul
    ((continuous_tilt _).comp (continuous_outputP g))).mul (hf.comp (continuous_act _))

variable (Γ) [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]

include Γ in
theorem push_dual (L : ℝ) (θ : Weight 7) (g : G 7) (f u : K → ℂ) :
    ∫ x, tiltedPush (tilt (phase L θ)) g f x * u x ∂rotationHaar 7 =
      ∫ y, f y * (osc L θ y g * u (act g y)) ∂rotationHaar 7 := by
  let F (x : K) := tilt (phase L θ) (outputP g x) * f (act g⁻¹ x) * u x
  have htop : ∀ᵐ x ∂rotationHaar 7, jacobian g x < ∞ :=
    .of_forall fun x => (jacobian_ne_top _ _).lt_top
  calc
    _ = ∫ x, (jacobian g x).toReal • F x ∂rotationHaar 7 := by
      simp only [F,tiltedPush,Complex.real_smul,mul_assoc]
    _ = ∫ x, F x ∂(rotationHaar 7).withDensity (jacobian g) :=
      (integral_withDensity_eq_integral_toReal_smul (jacobian_measurable g) htop F).symm
    _ = ∫ x, F (act g x) ∂rotationHaar 7 := by
      have he : MeasurableEmbedding (act g) := (actHomeomorph g).measurableEmbedding
      rw [← map_act Γ g,he.integral_map]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [F,outputP,cocycle_inverse,inv_inv,← act_mul,inv_mul_cancel,act_one]
      change osc L θ x g * f x * u (act g x) = _
      ring

variable {Γ}

omit [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)] in
private theorem integral_avg (w : Walk Γ R L) (F : G 7 → K → ℂ)
    (hf : ∀ g, Continuous (F g)) :
    ∫ x, avg w (fun g => F g x) ∂rotationHaar 7 =
      avg w (fun g => ∫ x, F g x ∂rotationHaar 7) := by
  have hi (g : G 7) (_ : g ∈ w.S) :
      Integrable (fun x => w.p g • F g x) (rotationHaar 7) := by
    have h : Continuous (fun x => w.p g • F g x) := (hf g).const_smul (w.p g)
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold avg
  rw [integral_finsetSum _ hi]
  simp only [integral_smul]

theorem transfer_dual (w : Walk Γ R L) (θ : Weight 7) {f u : K → ℂ}
    (hf : Continuous f) (hu : Continuous u) :
    ∫ x, tiltedTransfer (tilt (phase L θ)) w.S w.p f x * u x ∂rotationHaar 7 =
      ∫ y, f y * twisted w θ u y ∂rotationHaar 7 := by
  have h₁ (x : K) : tiltedTransfer (tilt (phase L θ)) w.S w.p f x * u x =
      avg w (fun g => tiltedPush (tilt (phase L θ)) g f x * u x) := by
    rw [avg_cmul_right,avg_complex]
    rfl
  have h₂ (x : K) : f x * twisted w θ u x =
      avg w (fun g => f x * (osc L θ x g * u (act g x))) :=
    (avg_cmul _ _ _).symm
  simp_rw [h₁,h₂]
  rw [integral_avg w (fun g x => tiltedPush (tilt (phase L θ)) g f x * u x)
    (fun g => (push_continuous L θ g hf).mul hu),
    integral_avg w (fun g x => f x * (osc L θ x g * u (act g x)))
      (fun g => hf.mul ((continuous_osc _ _ g).mul (hu.comp (continuous_act _))))]
  exact avg_congr w fun g _ => push_dual Γ L θ g f u

omit [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)] in
theorem continuous_forward (w : Walk Γ R L) (θ : Weight 7) (n : ℕ) :
    Continuous ((tiltedTransfer (tilt (phase L θ)) w.S w.p)^[n] (fun _ => 1)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact continuous_tiltedTransfer (continuous_tilt _) _ _ ih

theorem forward_dual (w : Walk Γ R L) (θ : Weight 7) (n : ℕ) {u : K → ℂ} (hu : Continuous u) :
    ∫ x, (tiltedTransfer (tilt (phase L θ)) w.S w.p)^[n] (fun _ => 1) x * u x ∂rotationHaar 7 =
      ∫ y, (twisted w θ)^[n] u y ∂rotationHaar 7 := by
  induction n generalizing u with
  | zero => simp only [Function.iterate_zero_apply,one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply' (tiltedTransfer _ _ _),transfer_dual w _ (continuous_forward _ _ _) hu,
      Function.iterate_succ_apply (twisted w θ)]
    exact ih (continuous_twisted w θ hu)

theorem omega_eq (w : Walk Γ R L) (n : ℕ) (θ : Weight 7) :
    omega w n θ = ∫ y, (twisted w θ)^[n] (fun _ => 1) y ∂rotationHaar 7 := by
  unfold omega
  simpa only [mul_one] using forward_dual w θ n (u := fun _ => 1) continuous_const

@[simp] theorem omega_zero (w : Walk Γ R L) (n : ℕ) : omega w n 0 = 1 := by
  have he : twisted w 0 (fun _ => 1) = (fun _ => 1) := by
    funext x
    simp only [twisted,osc,wave_zero,mul_one,avg_const]
  rw [omega_eq,Function.iterate_fixed he n,integral_const,Measure.real,rotationHaar_univ]
  simp

theorem omega_decay (h : Prepared w C) {θ : Weight 7} (hθ : ‖θ‖ ≤ 1) (n : ℕ) :
    ‖omega w n θ‖ ≤ Real.exp (-(gap C/2) * n * ‖θ‖^2) := by
  rw [omega_eq]
  refine (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (twisted_decay h hθ n))).trans_eq ?_
  rw [Measure.real,rotationHaar_univ,ENNReal.toReal_one,mul_one]

end KLP.Scalar
