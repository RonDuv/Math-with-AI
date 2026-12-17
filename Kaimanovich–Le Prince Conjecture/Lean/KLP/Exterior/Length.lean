import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed

/-! Euclidean lengths written on ordinary finite coordinate vectors. -/
noncomputable section
namespace KLP.Exterior
open Matrix

variable {ι : Type} [Fintype ι]

def len (v : ι → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖

theorem len_nonneg (v : ι → ℝ) : 0 ≤ len v := norm_nonneg _

theorem len_sq (v : ι → ℝ) : len v ^ 2 = ∑ i, v i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (WithLp.toLp _ v)

theorem len_dot (v : ι → ℝ) : len v ^ 2 = v ⬝ᵥ v := by
  rw [len_sq]
  simp only [dotProduct, sq]

theorem len_smul (t : ℝ) (v : ι → ℝ) : len (t • v) = |t| * len v := by
  unfold len
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem len_add_le (u v : ι → ℝ) : len (u + v) ≤ len u + len v :=
  norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem len_sub_le (u v : ι → ℝ) : len (u - v) ≤ len u + len v :=
  norm_sub_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem abs_sub_len_le (u v : ι → ℝ) : |len u - len v| ≤ len (u-v) :=
  abs_norm_sub_norm_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem abs_le_len (v : ι → ℝ) (i : ι) : |v i| ≤ len v := by
  rw [← sq_le_sq₀ (abs_nonneg _) (len_nonneg _), sq_abs, len_sq]
  exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem dot_orthogonal [DecidableEq ι] {A : Matrix ι ι ℝ} (ha : Aᵀ * A = 1)
    (v w : ι → ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := by
  rw [← Matrix.vecMul_transpose A v, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ha, Matrix.one_mulVec]

theorem len_orthogonal [DecidableEq ι] {A : Matrix ι ι ℝ} (ha : Aᵀ * A = 1)
    (v : ι → ℝ) : len (A *ᵥ v) = len v := by
  rw [← sq_eq_sq₀ (len_nonneg _) (len_nonneg _), len_dot, len_dot, dot_orthogonal ha]

theorem len_col [DecidableEq ι] {A : Matrix ι ι ℝ} (ha : Aᵀ * A = 1)
    (i : ι) : len (A.col i) = 1 := by
  rw [← Matrix.mulVec_single_one, len_orthogonal ha,
    ← sq_eq_sq₀ (len_nonneg _) zero_le_one, len_dot, dotProduct_single_one]
  simp

theorem len_diag_le [DecidableEq ι] (v w : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, |v i| ≤ C) : len (Matrix.diagonal v *ᵥ w) ≤ C * len w := by
  rw [← sq_le_sq₀ (len_nonneg _) (mul_nonneg hc (len_nonneg _)), mul_pow, len_sq,
    len_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) _) (sq_nonneg _)

theorem continuous_len : Continuous (len (ι := ι)) :=
  (PiLp.continuous_toLp 2 _).norm

end KLP.Exterior
