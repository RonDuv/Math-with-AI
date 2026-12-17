import KLP.Kernel.Normalized
import KLP.Products.Transfer
import KLP.Scalar.Window

/-! The normalized orbit has the true scalar coefficient of the tilted
walk. Its squared norm is a fixed factor times the angular squared norm,
and that factor is at least one whenever the base has unit mean. -/

open KLP.Haar KLP.Shell KLP.Scalar MeasureTheory
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section
namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  (C : Cutoffs Γ) {R L : ℝ} {τ : positive 7 →* ℂ}

theorem integral_J_factor (hτ : Continuous τ) {f : rotations 7 → ℂ} (hf : Continuous f) :
    (∫ z, C.J τ f z ∂dz Γ) =
      (((covol Γ)⁻¹ : ℝ) : ℂ) * (∫ p, (C.χ p : ℂ) * τ p⁻¹ ∂rightP 7) *
        (∫ k, f k ∂rotationHaar 7) := by
  rw [Cutoffs.J,integral_period_kp Γ (C.continuous_liftTerm hτ hf) (C.compact_liftTerm τ f)]
  simp only [Cutoffs.liftTerm,kPart_mul,pPart_mul,← mul_assoc,integral_mul_const,
    integral_const_mul,Complex.real_smul]

theorem integral_J (hτ : Continuous τ) {f : rotations 7 → ℂ} (hf : Continuous f) :
    (∫ z, C.J τ f z ∂dz Γ) = baseMass C hτ * (∫ k, f k ∂rotationHaar 7) := by
  rw [baseMass,Cutoffs.baseVec, mean_asL2]
  change _ = (∫ z, C.J τ 1 z ∂dz Γ) * _
  rw [integral_J_factor C hτ hf,integral_J_factor C hτ (f := 1) continuous_const]
  simp [Measure.real,rotationHaar_univ]

theorem baseVec_norm_sq (hτ : Continuous τ) : ‖C.baseVec hτ‖^2 = C.liftMass τ := by
  rw [Cutoffs.baseVec,norm_sq_asL2]
  change (∫ z, ‖C.J τ 1 z‖^2 ∂dz Γ) = _
  rw [C.integral_sq_J hτ (f := 1) continuous_const]
  simp [Measure.real,rotationHaar_univ]

variable (w : Walk Γ R L)

theorem iterate_eq_D (θ : Weight 7) (n : ℕ) :
    (C.T (tilt (phase L θ)) w.S w.p)^[n] (C.base (tilt (phase L θ))) =
      C.J (tilt (phase L θ)) (w.D n θ) := by
  rw [Cutoffs.base,C.iterate_T_J]
  exact congrArg (C.J _) (funext (w.D_power θ n)).symm

private theorem continuous_section (f : Weight 7 → rotations 7 → ℂ)
    (hf : Continuous fun z : Weight 7 × rotations 7 => f z.1 z.2)
    (θ : Weight 7) : Continuous (f θ) := by
  have hc : Continuous (fun k : rotations 7 => (θ,k)) := continuous_const.prodMk continuous_id
  exact hf.comp hc

theorem D_continuous (θ : Weight 7) (n : ℕ) : Continuous (w.D n θ) :=
  continuous_section (w.D n) (w.continuous_D n) θ

theorem mean_orbit (θ : Weight 7) (n : ℕ) :
    mean Γ (((walkAmp C w (continuous_tilt (phase L θ))).op.toLinearMap ^ n)
      (C.baseVec (continuous_tilt (phase L θ)))) =
      baseMass C (continuous_tilt (phase L θ)) * omega w n θ := by
  rw [walkAmp,C.op_pow_baseVec _ _ _ w.mem (fun _ => w.p_zero), mean_asL2,omega_D]
  change (∫ z, (C.T (tilt (phase L θ)) w.S w.p)^[n] (C.base (tilt (phase L θ))) z ∂dz Γ) = _
  rw [iterate_eq_D,integral_J C (continuous_tilt _) (D_continuous w θ n)]

theorem norm_orbit (θ : Weight 7) (n : ℕ) :
    ‖((walkAmp C w (continuous_tilt (phase L θ))).op.toLinearMap ^ n)
      (C.baseVec (continuous_tilt (phase L θ)))‖ ^ 2 =
      ‖C.baseVec (continuous_tilt (phase L θ))‖^2 *
        ∫ k, ‖w.D n θ k‖^2 ∂rotationHaar 7 := by
  rw [walkAmp,C.norm_sq_op_pow _ _ _ w.mem (fun _ => w.p_zero),iterate_eq_D,
    C.integral_sq_J (continuous_tilt _) (D_continuous w θ n),baseVec_norm_sq]

theorem norm_normalized_orbit (θ : Weight 7) (n : ℕ) :
    ‖((walkAmp C w (continuous_tilt (phase L θ))).op.toLinearMap ^ n)
      (normalizedBase C (continuous_tilt (phase L θ)))‖ ^ 2 =
      ‖normalizedBase C (continuous_tilt (phase L θ))‖^2 *
        ∫ k, ‖w.D n θ k‖^2 ∂rotationHaar 7 := by
  rw [normalizedBase,map_smul,norm_smul,norm_smul,mul_pow,mul_pow,norm_orbit,mul_assoc]

variable {C} {θ : Weight 7}

theorem mean_normalized_orbit
    (hb : mean Γ (normalizedBase C (continuous_tilt (phase L θ))) = 1) (n : ℕ) :
    mean Γ (((walkAmp C w (continuous_tilt (phase L θ))).op.toLinearMap ^ n)
      (normalizedBase C (continuous_tilt (phase L θ)))) = omega w n θ := by
  rw [normalizedBase,map_smul,smul_eq_mul] at hb
  change (baseMass C (continuous_tilt (phase L θ)))⁻¹ *
    baseMass C (continuous_tilt (phase L θ)) = 1 at hb
  rw [normalizedBase,map_smul,map_smul,mean_orbit,smul_eq_mul,← mul_assoc,hb,one_mul]

theorem angular_le_orbit
    (hb : mean Γ (normalizedBase C (continuous_tilt (phase L θ))) = 1) (n : ℕ) :
    (∫ k, ‖w.D n θ k‖^2 ∂rotationHaar 7) ≤
      ‖((walkAmp C w (continuous_tilt (phase L θ))).op.toLinearMap ^ n)
        (normalizedBase C (continuous_tilt (phase L θ)))‖ ^ 2 := by
  rw [norm_normalized_orbit]
  apply le_mul_of_one_le_left (integral_nonneg (fun _ => sq_nonneg _))
  have h := mean_le Γ (normalizedBase C (continuous_tilt (phase L θ)))
  rw [hb,norm_one] at h
  exact one_le_pow₀ h

end KLP.Kernel
