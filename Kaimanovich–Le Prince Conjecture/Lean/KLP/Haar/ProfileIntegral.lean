import KLP.Haar.Kernel
import KLP.Haar.LiftIntegral
import Mathlib.Tactic.Ring

/-! Translation in the positive triangular integral of the bi-rotation profile. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

def BiRotation (w : G d → ℝ) : Prop :=
  ∀ (k l : rotations d) (g : G d), w (k.val * g * l.val⁻¹) = w g

def profileP (τ : positive d →* ℂ) (w : G d → ℝ) (p : positive d) : ℂ :=
  w p.val * τ p

variable {τ : positive d →* ℂ} {w : G d → ℝ}

theorem continuous_profileP (hτ : Continuous τ) (hw : Continuous w) :
    Continuous (profileP τ w) :=
  (Complex.continuous_ofReal.comp (hw.comp continuous_subtype_val)).mul hτ

theorem compact_profileP (τ : positive d →* ℂ) (hc : HasCompactSupport w) :
    HasCompactSupport (profileP τ w) := by
  have hv : HasCompactSupport (fun p : positive d => w p.val) := by
    simpa only [Subgroup.coe_one, one_mul] using compact_fibre hc (1 : rotations d)
  apply HasCompactSupport.of_support_subset_isCompact hv
  intro p hp
  exact subset_tsupport _ fun h => hp (by simp [profileP, h])

def shiftP (u v : positive d) : positive d ≃ₜ positive d :=
  (Homeomorph.mulLeft u).trans (Homeomorph.mulRight v⁻¹)

theorem integral_shiftP (u v : positive d) (f : positive d → ℂ) :
    (∫ p, f (shiftP u v p) ∂rightP d) =
      (Real.exp (-delta (weight u)) : ℂ) * ∫ p, f p ∂rightP d := by
  change (∫ p, f (u * p * v⁻¹) ∂rightP d) = _
  rw [integral_rightP_left u (fun q => f (q * v⁻¹)), Complex.real_smul,
    integral_rightP_right]

theorem shiftP_character (τ : positive d →* ℂ) (u v p : positive d) :
    τ p = τ (u⁻¹) * τ (shiftP u v p) * τ v := by
  change τ p = τ (u⁻¹) * τ (u * p * v⁻¹) * τ v
  rw [← map_mul, ← map_mul, mul_assoc _ _ v, inv_mul_cancel_right, inv_mul_cancel_left]

namespace Cutoffs

variable {Γ : Subgroup (G d)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (C : Cutoffs Γ)

theorem repWeight_bi (hbi : BiRotation w) (k : rotations d) (u p : positive d) (y : G d) :
    C.repWeight w (k.val * u.val) p y = (w (shiftP u (pPart y) p).val : ℂ) * C.ξ y := by
  rw [repWeight]
  have he : k.val * u.val * p.val * y⁻¹ =
      k.val * (shiftP u (pPart y) p).val * (kPart y).val⁻¹ := by
    change _ = k.val * (u * p * (pPart y)⁻¹).val * (kPart y).val⁻¹
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_assoc,
      mul_assoc, mul_assoc, ← mul_inv_rev, factor, mul_assoc]
  rw [he, hbi k (kPart y)]

theorem repWeight_tilt (τ : positive d →* ℂ) (hbi : BiRotation w)
    (k : rotations d) (u : positive d) (y : G d) :
    (fun p => τ p * C.repWeight w (k.val * u.val) p y) =
      fun p => (τ (u⁻¹) * (τ (pPart y) * C.ξ y)) * profileP τ w (shiftP u (pPart y) p) := by
  funext p
  rw [C.repWeight_bi hbi, shiftP_character τ u (pPart y) p, profileP]
  ring

theorem integrable_repWeight (hτ : Continuous τ) (hw : Continuous w)
    (hc : HasCompactSupport w) (hbi : BiRotation w)
    (k : rotations d) (u : positive d) (y : G d) :
    Integrable (fun p => τ p * C.repWeight w (k.val * u.val) p y) (rightP d) := by
  rw [C.repWeight_tilt τ hbi]
  have hm := (continuous_profileP hτ hw).comp (shiftP u (pPart y)).continuous
  have hk := (compact_profileP τ hc).comp_homeomorph (shiftP u (pPart y))
  exact (hm.integrable_of_hasCompactSupport hk).const_mul _

def averageFactor (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    (τ : positive d →* ℂ) (w : G d → ℝ) : ℂ :=
  (covol Γ : ℂ)⁻¹ * ∫ p, profileP τ w p ∂rightP d

theorem integral_repWeight (τ : positive d →* ℂ) (hbi : BiRotation w)
    (k : rotations d) (u : positive d) (y : G d) :
    C.sourceWeight u * (∫ p, τ p * C.repWeight w (k.val * u.val) p y ∂rightP d) =
      averageFactor Γ τ w * C.liftTerm τ 1 (k.val * u.val) * (τ (pPart y) * C.ξ y) := by
  rw [C.repWeight_tilt τ hbi, integral_const_mul, integral_shiftP, sourceWeight, averageFactor,
    liftTerm, pPart_mul, Pi.one_apply, mul_one]
  have he : (Real.exp (delta (weight u)) : ℂ) * Real.exp (-delta (weight u)) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  calc
    _ = ((Real.exp (delta (weight u)) : ℂ) * Real.exp (-delta (weight u))) *
        ((covol Γ : ℂ)⁻¹ * (∫ p, profileP τ w p ∂rightP d) *
          (C.χ u * τ (u⁻¹)) * (τ (pPart y) * C.ξ y)) := by ac_rfl
    _ = _ := by rw [he, one_mul]

end Cutoffs
end KLP.Haar
