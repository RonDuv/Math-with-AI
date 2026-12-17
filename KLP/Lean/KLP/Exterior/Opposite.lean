import KLP.Exterior.Rows
import KLP.Exterior.Good

/-! A fixed signed reversal and exact coordinates of the opposite cell. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

private theorem exists_signed_reverse :
    ∃ w : K, ∀ g : G 7, (w.val⁻¹ * g * w.val).val = g.val.submatrix Fin.rev Fin.rev := by
  let p : Equiv.Perm (Fin 7) := Fin.revPerm
  let Q := (1 : M).submatrix id p
  have hQ : Qᵀ * Q = 1 := by
    rw [show Q = (1 : M).submatrix id p from rfl, transpose_submatrix,
      ← Matrix.submatrix_mul _ _ p id p Function.bijective_id, Matrix.transpose_one, Matrix.one_mul,
      submatrix_one_equiv]
  obtain ⟨w,hw⟩ := orient Q hQ
  refine ⟨w,fun g => ?_⟩
  have hu : Qᵀ * g.val * Q = g.val.submatrix p p := by
    rw [show Q = (1 : M).submatrix id p from rfl, transpose_submatrix, Matrix.transpose_one]
    conv_rhs =>
      rw [← Matrix.one_mul g.val,← Matrix.mul_one ((1:M) * g.val),
        Matrix.submatrix_mul _ _ p id p Function.bijective_id,
        Matrix.submatrix_mul _ _ p id id Function.bijective_id, Matrix.submatrix_id_id]
  rw [← (rotation_iff_inverse _).mp w.property,SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_transpose]
  change _ = g.val.submatrix p p
  rcases hw with h | h
  · rw [h,hu]
  · rw [h,transpose_neg,Matrix.neg_mul,neg_mul_neg,hu]

def reversal : K := Classical.choose exists_signed_reverse

theorem reversal_conj (g : G 7) :
    (reversal.val⁻¹ * g * reversal.val).val = g.val.submatrix Fin.rev Fin.rev :=
  Classical.choose_spec exists_signed_reverse g

theorem reversal_diag (t : Weight 7) :
    (a (-t)).val * reversal.val = reversal.val * (a (reverse t)).val := by
  apply (inv_mul_eq_iff_eq_mul).mp
  rw [← mul_assoc]
  apply Subtype.ext
  change (reversal.val⁻¹ * (a (-t)).val * reversal.val).val = (a (reverse t)).val.val
  rw [reversal_conj, a_val, a_val]
  change (Matrix.diagonal _).submatrix (Fin.revPerm : Equiv.Perm (Fin 7)) Fin.revPerm = _
  rw [Matrix.submatrix_diagonal_equiv]
  exact congrArg Matrix.diagonal (funext fun i => congrArg Real.exp (height_reverse t i).symm)

def mirrorRoot (r : Root 7) : Root 7 :=
  ⟨(r.val.2.rev,r.val.1.rev), Fin.rev_lt_rev.mpr r.property⟩

def mirror (v : NCoords 7) : NCoords 7 := v ∘ mirrorRoot

theorem mirror_involutive (v : NCoords 7) : mirror (mirror v) = v := by
  funext r
  have h : mirrorRoot (mirrorRoot r) = r := by
    apply Subtype.ext
    simp only [mirrorRoot,Fin.rev_rev]
  exact congrArg v h

def lower (v : NCoords 7) : G 7 := (unipotent v).val.transpose

theorem reversal_unipotent (v : NCoords 7) :
    reversal.val⁻¹ * (unipotent v).val * reversal.val = lower (mirror v) := by
  apply Subtype.ext
  rw [reversal_conj,lower,SpecialLinearGroup.coe_transpose,unipotent_val,unipotent_val]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.transpose_apply,Matrix.add_apply, Matrix.one_apply,
    strict_apply,Fin.rev_lt_rev,Fin.rev_inj]
  simp only [eq_comm,mirror, Function.comp_apply,mirrorRoot]

theorem lower_minor (v : NCoords 7) (i : Index) (j : Fin 7) (hij : row i ≤ j) :
    extMat i (lower v) (replaceFace i j hij) (front i) =
      (unipotent v).val (row i) j := by
  rw [extMat,lower,SpecialLinearGroup.coe_transpose,compound_transpose, Matrix.transpose_apply]
  exact unit_minor _ _ _ _

theorem lower_front (v : NCoords 7) (i : Index) :
    extMat i (lower v) (front i) (front i) = 1 := by
  rw [extMat,lower,SpecialLinearGroup.coe_transpose,compound_transpose, Matrix.transpose_apply]
  have h := congrFun (extMat_prefix i (unipotent v)) (front i)
  rw [weight_unipotent, Pi.zero_apply, Real.exp_zero, one_smul, Pi.single_eq_same] at h
  exact h

theorem lower_expansion (v : NCoords 7) (i : Index) : 0 ≤ sigma (lower v) 1 i := by
  rw [← Real.exp_le_exp,Real.exp_zero,← len_frame_action,frame_one, Matrix.mulVec_single_one]
  have h := abs_le_len ((extMat i (lower v)).col (front i)) (front i)
  change |extMat i (lower v) _ _| ≤ _ at h
  rw [lower_front,abs_one] at h
  exact h

theorem opposite_act (v : NCoords 7) :
    act (unipotent v).val reversal = reversal * act (lower (mirror v)) 1 := by
  have he : (unipotent v).val * reversal.val =
      reversal.val * (lower (mirror v) * (1:K).val) := by
    rw [← reversal_unipotent, Subgroup.coe_one, mul_one, ← mul_assoc,mul_inv_cancel_left]
  rw [act,he,kPart_mul_left]
  rfl

theorem opposite_sigma (v : NCoords 7) :
    sigma (unipotent v).val reversal = sigma (lower (mirror v)) 1 := by
  have he : (unipotent v).val * reversal.val =
      reversal.val * (lower (mirror v) * (1:K).val) := by
    rw [← reversal_unipotent, Subgroup.coe_one, mul_one, ← mul_assoc,mul_inv_cancel_left]
  rw [sigma,cocycle,he,pPart_mul_left]
  rfl

theorem opposite_expansion (v : NCoords 7) (i : Index) :
    0 ≤ sigma (unipotent v).val reversal i := by
  rw [opposite_sigma]
  exact lower_expansion _ _

end KLP.Exterior
