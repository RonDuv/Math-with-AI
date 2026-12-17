import KLP.Exterior.Gauge

/-! A single prefix minor detects each upper triangular entry. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

/-- The row number in the ambient matrix, counting from zero. -/
def row (i : Index) : Fin 7 := ⟨i.val,by omega⟩

/-- Replace only the last column of the leading block by a later one. -/
def replaceColumn (i : Index) (j : Fin 7) (hij : row i ≤ j) : Fin (i.val+1) ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono
    (fun u => if u.val = i.val then j else (⟨u.val, by omega⟩ : Fin 7))
    (by
      intro u v huv
      have hi : i.val ≤ j.val := hij
      dsimp only
      apply Fin.lt_def.mpr
      split_ifs <;> try dsimp only
      all_goals omega)

def replaceFace (i : Index) (j : Fin 7) (hij : row i ≤ j) : Face i :=
  Set.powersetCard.ofFinEmbEquiv (replaceColumn i j hij)

theorem indices_replace (i : Index) (j : Fin 7) (hij : row i ≤ j) :
    indices (replaceFace i j hij) = replaceColumn i j hij := Equiv.symm_apply_apply _ _

theorem replaceColumn_early (i : Index) (j : Fin 7) (hij : row i ≤ j)
    (u : Fin (i.val+1)) (hu : u.val < i.val) :
    replaceColumn i j hij u = indices (front i) u := by
  apply Fin.ext
  rw [front_val]
  change (if u.val = i.val then j else (⟨u.val, by omega⟩ : Fin 7)).val = _
  rw [ite_eq_right hu.ne]

theorem replaceColumn_last (i : Index) (j : Fin 7) (hij : row i ≤ j) :
    replaceColumn i j hij (Fin.last _) = j := by
  change (if (Fin.last i.val).val = i.val then j else (⟨i.val, by omega⟩ : Fin 7)) = _
  rw [Fin.val_last, ite_eq_left rfl]

theorem unit_minor (v : NCoords 7) (i : Index) (j : Fin 7) (hij : row i ≤ j) :
    extMat i (unipotent v).val (front i) (replaceFace i j hij) =
      (unipotent v).val (row i) j := by
  rw [extMat,compound_apply,indices_replace]
  have hup : ((unipotent v).val.val.submatrix (indices (front i))
      (replaceColumn i j hij)).IsUpperTriangular := by
    intro a b hab
    have ha : b < a := hab
    rw [Matrix.submatrix_apply, replaceColumn_early _ _ _ _ (by omega)]
    exact (mem_parabolic _).mp (unipotent v).property.1 _ _ ((indices _).strictMono ha)
  have hlast : indices (front i) (Fin.last _) = row i := Fin.ext (front_val _ _)
  rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_castSucc,
    Matrix.submatrix_apply,replaceColumn_last, hlast]
  have hone : ∀ u : Fin i.val, (unipotent v).val.val
      (indices (front i) u.castSucc) (replaceColumn i j hij u.castSucc) = 1 := by
    intro u
    rw [replaceColumn_early _ _ _ _ u.isLt]
    exact unipotent_diag _ _
  simp only [Matrix.submatrix_apply, hone, Finset.prod_const_one, one_mul]

theorem minor_a_mul (v : NCoords 7) (t : Weight 7) (i : Index)
    (j : Fin 7) (hij : row i ≤ j) :
    extMat i ((a t).val * (unipotent v).val) (front i) (replaceFace i j hij) =
      Real.exp (t i) * (unipotent v).val (row i) j := by
  rw [extMat_mul,extMat_a,Matrix.diagonal_mul,cost_front,unit_minor]

theorem upper_entry_le (v : NCoords 7) (t : Weight 7) (i : Index)
    (j : Fin 7) (hij : row i ≤ j) :
    |(unipotent v).val (row i) j| ≤
      Real.exp (kappa ((a t).val * (unipotent v).val) i - t i) := by
  have h := extMat_entry_le ((a t).val * (unipotent v).val) i (front i) (replaceFace i j hij)
  rw [minor_a_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm] at h
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h

theorem nAfter_entry_le (p : positive 7) (i : Index) (j : Fin 7) (hij : row i ≤ j) :
    |(unipotent (nAfter p)).val (row i) j| ≤
      Real.exp (kappa p.val i - weight p i) := by
  have h := upper_entry_le (nAfter p) (weight p) i j hij
  rw [← Subgroup.coe_mul, a_nAfter] at h
  exact h

end KLP.Exterior
