import KLP.Exterior.Chart
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Lipschitz estimates for minors on entry-bounded matrices. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

def determinant (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ :=
  ⟨Matrix.detRowAlternating.toMultilinearMap, by
    have h : Continuous (fun x : Fin n → Fin n → ℝ => Matrix.of x) :=
      continuous_id.matrixOf
    exact h.matrix_det⟩

private theorem rows_norm_le {n : ℕ} (x : Fin n → Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, |x i j| ≤ r) : ‖x‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).mpr fun i => (pi_norm_le_iff_of_nonneg hr).mpr fun j => h i j

theorem det_sub_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {R d : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hA : ∀ i j, |A i j| ≤ R) (hB : ∀ i j, |B i j| ≤ R)
    (hab : ∀ i j, |A i j - B i j| ≤ d) :
    |A.det - B.det| ≤ ‖determinant n‖ * n * R ^ (n-1) * d := by
  let a := fun i j => A i j
  let b := fun i j => B i j
  have ha := rows_norm_le a hR hA
  have hb := rows_norm_le b hR hB
  have hc := rows_norm_le (a-b) hd hab
  have h := (determinant n).norm_image_sub_le a b
  rw [Fintype.card_fin,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg a))
      (max_le ha hb) _) (by positivity)) hc (norm_nonneg _) (by positivity))

def minorConst (i : Index) : ℝ :=
  ‖determinant (i.val+1)‖ * ((i.val+1 : ℕ) : ℝ)

theorem minorConst_nonneg (i : Index) : 0 ≤ minorConst i := by
  unfold minorConst
  positivity

theorem minor_sub_le {g h : G 7} {R d : ℝ}
    (hR : 1 ≤ R) (hd : 0 ≤ d) (hg : ∀ i j, |g i j| ≤ R) (hh : ∀ i j, |h i j| ≤ R)
    (hgh : ∀ i j, |g i j - h i j| ≤ d) (i : Index) (I J : Face i) :
    |extMat i g I J - extMat i h I J| ≤ minorConst i * R ^ 5 * d := by
  unfold extMat
  rw [compound_apply,compound_apply]
  refine (det_sub_le (zero_le_one.trans hR) hd
    (fun _ _ => hg _ _) (fun _ _ => hh _ _) (fun _ _ => hgh _ _)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hR (by omega)) (minorConst_nonneg i)) hd

theorem len_uniform_le {ι : Type} [Fintype ι] (v : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |v i| ≤ B) : len v ≤ Real.sqrt (Fintype.card ι) * B := by
  rw [← sq_le_sq₀ (len_nonneg v) (mul_nonneg (Real.sqrt_nonneg _) hB),len_sq,
    mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : ι, B^2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    _ = _ := by simp

def colConst (i : Index) := Real.sqrt (Fintype.card (Face i)) * minorConst i

theorem colConst_nonneg (i : Index) : 0 ≤ colConst i :=
  mul_nonneg (Real.sqrt_nonneg _) (minorConst_nonneg i)

theorem col_sub_le {g h : G 7} {R d : ℝ}
    (hR : 1 ≤ R) (hd : 0 ≤ d) (hg : ∀ i j, |g i j| ≤ R) (hh : ∀ i j, |h i j| ≤ R)
    (hgh : ∀ i j, |g i j - h i j| ≤ d) (i : Index) (J : Face i) :
    len ((extMat i g).col J - (extMat i h).col J) ≤ colConst i * R ^ 5 * d := by
  have ht : 0 ≤ minorConst i * R^5 * d :=
    mul_nonneg (mul_nonneg (minorConst_nonneg i) (pow_nonneg (zero_le_one.trans hR) _)) hd
  refine (len_uniform_le _ ht (fun I => minor_sub_le hR hd hg hh hgh i I J)).trans_eq ?_
  simp only [colConst,mul_assoc]

theorem first_col_sub_le {g h : G 7} {R d : ℝ}
    (hR : 1 ≤ R) (hd : 0 ≤ d) (hg : ∀ i j, |g i j| ≤ R) (hh : ∀ i j, |h i j| ≤ R)
    (hgh : ∀ i j, |g i j - h i j| ≤ d) (i : Index) :
    len (extMat i g *ᵥ frame i 1 - extMat i h *ᵥ frame i 1) ≤ colConst i * R ^ 5 * d := by
  rw [frame_one,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  exact col_sub_le hR hd hg hh hgh i _

end KLP.Exterior
