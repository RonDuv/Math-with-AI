import KLP.Prefix.Frequency
import KLP.Kernel.Triangular
import KLP.Sampling.Terminal

/-! The leading entry of the transported lower root under an upper
triangular change of coordinates. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Spectral KLP.Prefix
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {i : Fin 7} (hi : i ≠ 0)

theorem root_entry (x : G 7) (t : ℝ) (j l : Fin 7) :
    (x⁻¹ * root hi t * x) j l - (1 : G 7) j l =
      x⁻¹ j i * t * x 0 l := by
  have he : (x⁻¹ * root hi t * x).val =
      (1 : G 7).val + (x⁻¹).val * Matrix.single i 0 t * x.val := by
    rw [show (1 : G 7).val = (1 : Matrix (Fin 7) (Fin 7) ℝ) from rfl]
    have hx : (x⁻¹).val * x.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel] <;> rfl
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, root_coe,
      mul_add, mul_one, add_mul, hx]
  change (x⁻¹ * root hi t * x).val j l - _ = _
  rw [he, Matrix.add_apply, add_sub_cancel_left, Matrix.mul_apply,
    Finset.sum_eq_single 0]
  · rw [Matrix.mul_single_apply_same]
  · intro s _ hs
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hs, zero_mul]
  · simp

def adjust (u : positive 7) (t : Weight 7) := u.val⁻¹ * (a t).val

theorem adj_entry (u : positive 7) (t : Weight 7) (w : ℝ) (j l : Fin 7) :
    ((adjust u t)⁻¹ * root hi w * adjust u t) j l - (1 : G 7) j l =
      u.val j i * w * (u⁻¹).val 0 l * Real.exp (height t l - height t j) := by
  rw [root_entry, adjust, mul_inv_rev, inv_inv, ← Subgroup.coe_inv, ← a_neg]
  change ((a (-t)).val.val * u.val.val) j i * w * ((u⁻¹).val.val * (a t).val.val) 0 l = _
  rw [a_val, a_val, Matrix.diagonal_mul, Matrix.mul_diagonal, height_neg, sub_eq_add_neg,
    Real.exp_add]
  ring

theorem leading_entry (u : positive 7) (t : Weight 7) (w : ℝ) :
    ((adjust u t)⁻¹ * root hi w * adjust u t) i 0 - (1 : G 7) i 0 =
      w * Real.exp (height t 0 - height t i + Sampling.logRatio i (weight u)) := by
  rw [adj_entry, ← a_weight_diag u i, ← a_weight_diag u⁻¹ 0,
    a_diag, a_diag, weight_inv, height_neg, Sampling.logRatio, Real.exp_add, Real.exp_sub]
  rw [Real.exp_neg, Real.exp_sub]
  ring

end KLP.Moving
