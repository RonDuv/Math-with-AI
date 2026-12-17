import KLP.Haar.Kernel
import KLP.Haar.LiftIntegral

/-! The exact lifted transfer after integration over the positive triangular group. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

/-- The substitution v = offset g k u * p for x = k u. -/
def offset (g : G d) (k : rotations d) (u : positive d) : positive d :=
  (outputP g k)⁻¹ * u

theorem offset_identity (g : G d) (k : rotations d) (u p : positive d) :
    g⁻¹ * (k.val * u.val * p.val) = (act g⁻¹ k).val * (offset g k u * p).val := by
  simp only [offset, outputP, inv_inv, Subgroup.coe_mul, ← mul_assoc, act_factor]

theorem offset_delta (g : G d) (k : rotations d) (u : positive d) :
    Real.exp (delta (weight u)) * Real.exp (-delta (weight (offset g k u))) =
      (jacobian g k).toReal := by
  rw [jacobian_outputP, ← Real.exp_add, offset, weight_mul, weight_inv, delta_add, delta_neg,
    neg_add, neg_neg, add_comm, add_assoc, neg_add_cancel, add_zero]

namespace Cutoffs

variable {Γ : Subgroup (G d)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (C : Cutoffs Γ) (τ : positive d →* ℂ)

theorem stepIntegrand_eq (F : Z Γ → ℂ) {g : G d} (hg : g ∈ Γ)
    (k : rotations d) (u p : positive d) :
    C.stepIntegrand τ F (k.val * u.val) g p =
      τ ((offset g k u)⁻¹) * C.returnTerm τ F ((act g⁻¹ k).val * (offset g k u * p).val) := by
  have he : invProj Γ ((act g⁻¹ k).val * (offset g k u * p).val) =
      invProj Γ (k.val * u.val * p.val) := by
    rw [← offset_identity]
    exact invProj_smul (⟨g⁻¹, Γ.inv_mem hg⟩ : Γ) _
  rw [stepIntegrand, returnTerm, he, pPart_mul, offset_identity, ← mul_assoc (τ ((offset g k u)⁻¹)),
    ← map_mul, inv_mul_cancel_left]

theorem integrable_stepIntegrand (hτ : Continuous τ) {F : Z Γ → ℂ} (hF : Continuous F)
    {g : G d} (hg : g ∈ Γ) (k : rotations d) (u : positive d) :
    Integrable (C.stepIntegrand τ F (k.val * u.val) g) (rightP d) := by
  let b := Homeomorph.mulLeft (offset g k u)
  have hc := (continuous_fibre (C.continuous_returnTerm hτ hF) (act g⁻¹ k)).comp b.continuous
  have hk := (compact_fibre (C.compact_returnTerm τ F) (act g⁻¹ k)).comp_homeomorph b
  have hi := hc.integrable_of_hasCompactSupport (μ := rightP d) hk
  exact (hi.const_mul (τ ((offset g k u)⁻¹))).congr
    (.of_forall fun p => (C.stepIntegrand_eq τ F hg k u p).symm)

theorem integral_stepIntegrand (F : Z Γ → ℂ) {g : G d} (hg : g ∈ Γ)
    (k : rotations d) (u : positive d) :
    (∫ p, C.stepIntegrand τ F (k.val * u.val) g p ∂rightP d) =
      τ ((offset g k u)⁻¹) * ((Real.exp (-delta (weight (offset g k u))) : ℂ) *
        ((covol Γ : ℂ) * C.I τ F (act g⁻¹ k))) := by
  have hv : (covol Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (covol_pos Γ).ne'
  simp only [C.stepIntegrand_eq τ F hg k u, integral_const_mul, I, mul_inv_cancel_left₀ hv]
  rw [integral_rightP_left (offset g k u)
    (fun v => C.returnTerm τ F ((act g⁻¹ k).val * v.val)), Complex.real_smul]

theorem source_step (F : Z Γ → ℂ) {g : G d} (hg : g ∈ Γ)
    (k : rotations d) (u : positive d) :
    C.sourceWeight u * (∫ p, C.stepIntegrand τ F (k.val * u.val) g p ∂rightP d) =
      C.χ u * (τ (u⁻¹) * tiltedPush τ g (C.I τ F) k) := by
  have hv : (covol Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (covol_pos Γ).ne'
  have hm : τ ((offset g k u)⁻¹) = τ (u⁻¹) * τ (outputP g k) := by
    rw [offset, mul_inv_rev, inv_inv, map_mul]
  rw [C.integral_stepIntegrand τ F hg k u, sourceWeight, hm, tiltedPush]
  calc
    _ = (C.χ u : ℂ) * (τ (u⁻¹) * ((Real.exp (delta (weight u)) : ℂ) *
        Real.exp (-delta (weight (offset g k u))) * τ (outputP g k) *
        ((covol Γ : ℂ)⁻¹ * (covol Γ : ℂ)) * C.I τ F (act g⁻¹ k))) := by ac_rfl
    _ = _ := by rw [← Complex.ofReal_mul, offset_delta, inv_mul_cancel₀ hv, mul_one]

/-- Exact equality with the integral kernel, including the forward Jacobian and
the tilt, for an arbitrary ambient profile with finite lattice support. -/
theorem T_kernel (hτ : Continuous τ) {w : G d → ℝ} {S : Finset (G d)}
    (hS : ∀ g ∈ S, g ∈ Γ) (hw : ∀ g ∈ Γ, g ∉ S → w g = 0)
    {F : Z Γ → ℂ} (hF : Continuous F) (z : Z Γ) :
    C.T τ S w F z = ∫ p, C.kernel τ w z p (zAct z p.val) * F (zAct z p.val) ∂rightP d := by
  obtain ⟨k, u, hx⟩ := C.exists_rep z
  have hi (g : G d) (hg : g ∈ S) :
      Integrable (fun p => (w g : ℂ) * C.stepIntegrand τ F (k.val * u.val) g p) (rightP d) :=
    (C.integrable_stepIntegrand τ hτ hF (hS g hg) k u).const_mul _
  simp only [hx.kernel_times τ w hS hw F, pPart_mul, integral_const_mul,
    integral_finsetSum S hi, T, hx.J_eq, liftTerm, kPart_mul, tiltedTransfer]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [mul_left_comm (τ (u⁻¹)), mul_left_comm (C.χ u : ℂ), ← C.source_step τ F (hS g hg) k u]
  ac_rfl

end Cutoffs
end KLP.Haar
