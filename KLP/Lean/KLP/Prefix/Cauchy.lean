import KLP.Prefix.Cells
import KLP.Energy.Group

/-! Weighted Cauchy inequality at one output frame. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

variable {Γ : Subgroup (G 7)} {R L C r D : ℝ} (w : Walk Γ R L)

theorem term_identity (n : ℕ) (g : G 7) (k : K) :
    (w.term n g k)^2 =
      Real.exp (-dOut g k) * w.square n g * (jacobian g k).toReal := by
  have hj : (jacobian g k).toReal = Real.exp (delta (tOut g k)) := jacobian_eq_exp _ _
  rw [Walk.term, Walk.square, hj, dOut, neg_sub, Real.exp_sub, mul_pow]
  field_simp

theorem term_sq (n : ℕ) (g : G 7) (k : K) (v : ℝ) (hd : D ≤ dOut g k) :
    (w.term n g k * v)^2 ≤
      Real.exp (-(7/8) * dOut g k) *
        (Real.exp (-D/8) * (w.square n g * (jacobian g k).toReal) * v^2) := by
  have he : Real.exp (-dOut g k) ≤ Real.exp (-(7/8)*dOut g k) * Real.exp (-D/8) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  rw [mul_pow, term_identity]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (w.square_nonneg _ _)) ENNReal.toReal_nonneg)
    (sq_nonneg v)).trans_eq ?_
  ring

def widthCost (C R r D : ℝ) := C * (28*R*r)^6 * Real.exp (-D/8)

theorem widthCost_nonneg (hC : 0 ≤ C) (R r D : ℝ) : 0 ≤ widthCost C R r D := by
  rw [widthCost]
  positivity

theorem weighted (hp : Packing Γ C) (n : ℕ) (B : Cell) (k : K)
    (hr : 1 ≤ 28*R*r) {S : Finset (G 7)} (hS : S ⊆ w.products n)
    (hs : ∀ g ∈ S, ‖rate R (tOut g k) - label B‖ ≤ r)
    (hd : ∀ g ∈ S, D ≤ dOut g k) (v : G 7 → ℝ) :
    (∑ g ∈ S, w.term n g k * v g)^2 ≤ widthCost C R r D *
      ∑ g ∈ S, w.square n g * (jacobian g k).toReal * (v g)^2 := by
  have hnn (g : G 7) : 0 ≤ w.square n g * (jacobian g k).toReal * (v g)^2 :=
    mul_nonneg (mul_nonneg (w.square_nonneg _ _) ENNReal.toReal_nonneg) (sq_nonneg _)
  have hx := packing hp w.R_pos hr B (fun g hg => w.product_mem n _ (hS hg)) k hs
  rw [widthCost, mul_assoc (C*_)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx
    (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun g _ => hnn g)))
  rw [Finset.mul_sum]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => (Real.exp_pos _).le
  · exact fun g _ => mul_nonneg (Real.exp_pos _).le (hnn g)
  · intro g hg
    rw [← mul_assoc (Real.exp (-D/8))]
    exact term_sq w n g k _ (hd g hg)

end KLP.Prefix
