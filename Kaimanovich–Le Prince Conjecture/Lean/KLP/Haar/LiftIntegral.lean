import KLP.Haar.Lift
import KLP.Haar.Fibres

/-! Continuity and normalization of the lifted and averaged packets. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar.Cutoffs

variable {d : ℕ} {Γ : Subgroup (G d)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (C : Cutoffs Γ) {τ : positive d →* ℂ}

theorem continuous_liftTerm (hτ : Continuous τ)
    {f : rotations d → ℂ} (hf : Continuous f) : Continuous (C.liftTerm τ f) :=
  (Complex.continuous_ofReal.comp (C.continuous_χ.comp (continuous_pPart d))).mul
    ((hτ.comp (continuous_pPart d).inv).mul (hf.comp (continuous_kPart d)))

theorem continuous_returnTerm (hτ : Continuous τ)
    {F : Z Γ → ℂ} (hF : Continuous F) : Continuous (C.returnTerm τ F) :=
  (hτ.comp (continuous_pPart d)).mul
    ((Complex.continuous_ofReal.comp C.continuous_ξ).mul (hF.comp (continuous_invProj Γ)))

theorem continuous_J (hτ : Continuous τ)
    {f : rotations d → ℂ} (hf : Continuous f) : Continuous (C.J τ f) :=
  continuous_period Γ (C.continuous_liftTerm hτ hf) (C.compact_liftTerm τ f)

theorem continuous_I (hτ : Continuous τ)
    {F : Z Γ → ℂ} (hF : Continuous F) : Continuous (C.I τ F) :=
  continuous_const.mul (continuous_fibre_integral (C.continuous_returnTerm hτ hF)
    (C.compact_returnTerm τ F))

theorem continuous_T (hτ : Continuous τ)
    (S : Finset (G d)) (b : G d → ℝ) {F : Z Γ → ℂ} (hF : Continuous F) :
    Continuous (C.T τ S b F) :=
  C.continuous_J hτ (continuous_tiltedTransfer hτ S b (C.continuous_I hτ hF))

variable (τ)

/-- Packet and functional in the averaged rank-one term. -/
def base : Z Γ → ℂ := C.J τ 1

def ell (F : Z Γ → ℂ) : ℂ := ∫ k, C.I τ F k ∂rotationHaar d

def returnWeight : Z Γ → ℂ := period Γ fun x => τ (pPart x) * C.ξ x

theorem returnWeight_mul (F : Z Γ → ℂ) (z : Z Γ) :
    C.returnWeight τ z * F z = period Γ (C.returnTerm τ F) z := by
  simp only [returnWeight, returnTerm, period, invProj_smul, reprZ_spec, ← mul_assoc,
    tsum_mul_right]

theorem returnWeight_zero (z : Z Γ) : C.returnWeight (tilt 0) z = 1 := by
  have he := congrArg Complex.ofReal (C.period_ξ z)
  simpa only [period, returnWeight, tilt_zero, one_mul, Complex.ofReal_tsum,
    Complex.ofReal_one] using he

@[simp] theorem ell_base : C.ell τ (C.base τ) = 1 := by
  simp [ell, base, I_J, Measure.real, rotationHaar_univ]

variable {τ}

theorem ell_eq (hτ : Continuous τ) {F : Z Γ → ℂ} (hF : Continuous F) :
    C.ell τ F = ∫ z, C.returnWeight τ z * F z ∂dz Γ := by
  simp only [returnWeight_mul]
  rw [integral_period_kp Γ (C.continuous_returnTerm hτ hF) (C.compact_returnTerm τ F),
    Complex.real_smul, Complex.ofReal_inv]
  exact integral_const_mul _ _

theorem integral_I_zero {F : Z Γ → ℂ} (hF : Continuous F) :
    (∫ k, C.I (tilt 0) F k ∂rotationHaar d) = ∫ z, F z ∂dz Γ := by
  change C.ell _ F = _
  rw [C.ell_eq (continuous_tilt _) hF]
  simp only [returnWeight_zero, one_mul]

theorem integral_J_zero {f : rotations d → ℂ} (hf : Continuous f) :
    (∫ z, C.J (tilt 0) f z ∂dz Γ) = ∫ k, f k ∂rotationHaar d := by
  rw [← C.integral_I_zero (C.continuous_J (continuous_tilt _) hf), I_J]

end KLP.Haar.Cutoffs
