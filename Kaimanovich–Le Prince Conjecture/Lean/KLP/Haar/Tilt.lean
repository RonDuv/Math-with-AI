import KLP.Haar.Density
import KLP.Haar.ParabolicHaar
import Mathlib.Analysis.Complex.Exponential

/-! Complex exponential characters and the tilted forward operators on rotations. -/

open MeasureTheory
open scoped ENNReal KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

/-- The factor exp(i θ · weight p / L) is obtained by putting i / L in the functional. -/
def tilt (θ : Weight d →ₗ[ℝ] ℂ) : positive d →* ℂ where
  toFun p := Complex.exp (θ (weight p))
  map_one' := by simp
  map_mul' p q := by rw [weight_mul, map_add, Complex.exp_add]

theorem continuous_tilt (θ : Weight d →ₗ[ℝ] ℂ) : Continuous (tilt θ) :=
  Complex.continuous_exp.comp (θ.continuous_of_finiteDimensional.comp (continuous_weight d))

@[simp] theorem tilt_zero (p : positive d) : tilt 0 p = 1 := by
  change Complex.exp ((0 : Weight d →ₗ[ℝ] ℂ) (weight p)) = 1
  simp

/-- The positive factor in g k' = k p with output k. -/
def outputP (g : G d) (k : rotations d) : positive d := (cocycle g⁻¹ k)⁻¹

theorem outputP_factor (g : G d) (k : rotations d) :
    k.val * (outputP g k).val = g * (act g⁻¹ k).val := by
  rw [outputP, Subgroup.coe_inv, mul_inv_eq_iff_eq_mul, mul_assoc, act_factor,
    mul_inv_cancel_left]

theorem weight_outputP (g : G d) (k : rotations d) :
    weight (outputP g k) = -sigma g⁻¹ k := weight_inv _

theorem jacobian_outputP (g : G d) (k : rotations d) :
    (jacobian g k).toReal = Real.exp (delta (weight (outputP g k))) := by
  rw [weight_outputP, jacobian_eq_exp]

theorem continuous_outputP (g : G d) : Continuous (outputP g) :=
  (continuous_cocycle g⁻¹).inv

theorem outputP_mul (g h : G d) (k : rotations d) :
    outputP (g * h) k = outputP g k * outputP h (act g⁻¹ k) := by
  simp only [outputP, mul_inv_rev, cocycle_mul]

def tiltedPush (τ : positive d →* ℂ) (g : G d) (f : rotations d → ℂ)
    (k : rotations d) : ℂ :=
  (jacobian g k).toReal * τ (outputP g k) * f (act g⁻¹ k)

theorem tiltedPush_mul (τ : positive d →* ℂ) (g h : G d) (f : rotations d → ℂ) :
    tiltedPush τ (g * h) f = tiltedPush τ g (tiltedPush τ h f) := by
  funext k
  simp only [tiltedPush, jacobian_mul, ENNReal.toReal_mul, Complex.ofReal_mul, outputP_mul,
    map_mul, mul_inv_rev, act_mul]
  ac_rfl

def tiltedTransfer (τ : positive d →* ℂ) (S : Finset (G d)) (b : G d → ℝ)
    (f : rotations d → ℂ) (k : rotations d) : ℂ :=
  ∑ g ∈ S, b g * tiltedPush τ g f k

theorem continuous_tiltedTransfer {τ : positive d →* ℂ} (hτ : Continuous τ)
    (S : Finset (G d)) (b : G d → ℝ)
    {f : rotations d → ℂ} (hf : Continuous f) :
    Continuous (tiltedTransfer τ S b f) :=
  continuous_finsetSum _ fun g _ => continuous_const.mul
    (((Complex.continuous_ofReal.comp (continuous_jacobian_real g)).mul
      (hτ.comp (continuous_outputP g))).mul (hf.comp (continuous_act g⁻¹)))

theorem tiltedTransfer_zero (S : Finset (G d)) (p : G d → ℝ≥0∞) (f : rotations d → ℝ) :
    tiltedTransfer (tilt 0) S (fun g => (p g).toReal) (fun k => f k) =
      fun k => (transfer S p f k : ℂ) := by
  funext k
  simp [tiltedTransfer, transfer, tiltedPush, pushDensity]

end KLP.Haar
