import KLP.Rows.Column

/-! Rank-one determinant update for a new column in Cholesky coordinates. -/
open KLP.Haar Matrix
set_option autoImplicit false
noncomputable section
namespace KLP.Rows

variable {d n : ℕ}

theorem update_det (L : RealMatrix n) (y : Fin n → ℝ) :
    (L * L.transpose +
      replicateCol Unit (L *ᵥ y) * replicateRow Unit (L *ᵥ y)).det =
    (L * L.transpose).det * (1 + ∑ i, y i ^ 2) := by
  have hc : replicateCol Unit (L *ᵥ y) = L * replicateCol Unit y := by
    ext i j
    rfl
  have hr : replicateRow Unit (L *ᵥ y) = replicateRow Unit y * L.transpose := by
    ext i j
    simp [mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  have hmul :
      L * L.transpose + replicateCol Unit (L *ᵥ y) * replicateRow Unit (L *ᵥ y) =
        L * (1 + replicateCol Unit y * replicateRow Unit y) * L.transpose := by
    rw [hc, hr, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  rw [hmul, det_mul, det_mul, det_one_add_replicateCol_mul_replicateRow, det_mul]
  simp only [dotProduct, sq]
  ring

theorem change_prefix (j : Fin d) (v : NCoords d) (y : Fin j.val → ℝ)
    (h : n ≤ j.val) (i : Fin n) :
    (change j v *ᵥ y) (Fin.castLE h i) =
      ((corner (h.trans j.isLt.le) (rowP v).val.val).transpose *ᵥ
        (fun l => y (Fin.castLE h l))) i := by
  rw [mulVec, mulVec]
  unfold dotProduct
  refine (sum_first h (fun k => change j v (Fin.castLE h i) k * y k) ?_).symm
  intro k hk
  rw [change, Matrix.transpose_apply, corner_apply, (mem_parabolic _).mp (rowP v).property.1 _ _
    (show Fin.castLE j.isLt.le (Fin.castLE h i) < Fin.castLE j.isLt.le k from
      i.isLt.trans_le hk), zero_mul]

theorem gram_new {j : Fin d} {v : NCoords d} (hv : Before v j.val)
    (y : Fin j.val → ℝ) (h : n ≤ j.val) :
    (corner (h.trans j.isLt.le) (gram (append j v (change j v *ᵥ y)))).det =
    (corner (h.trans j.isLt.le) (gram v)).det *
      (1 + ∑ i : Fin n, y (Fin.castLE h i) ^ 2) := by
  let L := (corner (h.trans j.isLt.le) (rowP v).val.val).transpose
  let u := fun i : Fin n => y (Fin.castLE h i)
  have he : corner (h.trans j.isLt.le) (gram v) = L * L.transpose := by
    simp [L, gram_corner]
  have ha : corner (h.trans j.isLt.le) (gram (append j v (change j v *ᵥ y))) =
      corner (h.trans j.isLt.le) (gram v) +
        replicateCol Unit (L *ᵥ u) * replicateRow Unit (L *ᵥ u) := by
    ext i k
    rw [Matrix.add_apply, corner_apply, corner_apply]
    have hg := gram_append hv (change j v *ᵥ y) (Fin.castLE h i) (Fin.castLE h k)
    rw [change_prefix, change_prefix] at hg
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply]
    exact hg
  rw [ha, he, update_det]

end KLP.Rows
