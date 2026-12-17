import KLP.Exterior.Frame
import KLP.Exterior.Kappa
import KLP.Exterior.Length

/-! The compact maximum is exactly the logarithm of the largest singular value
of the compound matrix. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

theorem len_frame (i : Index) (k : K) : len (frame i k) = 1 :=
  len_col (extMat_orthogonal i k) _

theorem len_frame_action (g : G 7) (k : K) (i : Index) :
    len (extMat i g *ᵥ frame i k) = Real.exp (sigma g k i) := by
  rw [extMat_frame, len_smul, abs_of_pos (Real.exp_pos _), len_frame, mul_one]

theorem len_a_le (t : Weight 7) (ht : Antitone (height t)) (i : Index) (v : Vec i) :
    len (extMat i (a t).val *ᵥ v) ≤ Real.exp (t i) * len v := by
  rw [extMat_a]
  refine len_diag_le _ _ (Real.exp_pos _).le fun I => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (cost_le i t ht I)

theorem kappa_diag (t : Weight 7) (ht : Antitone (height t)) :
    kappa (a t).val = t := by
  funext i
  apply le_antisymm
  · refine ciSup_le fun k => Real.exp_le_exp.mp ?_
    have h := len_a_le t ht i (frame i k)
    rw [len_frame_action, len_frame, mul_one] at h
    exact h
  · have h := sigma_le_kappa (a t).val 1 i
    rw [sigma_positive, weight_a] at h
    exact h

theorem svd (g : G 7) :
    Antitone (height (kappa g)) ∧ ∃ k l : K, g = k.val * (a (kappa g)).val * l.val := by
  obtain ⟨k,l,t,ht,he⟩ := exists_singular g
  have hk : kappa g = t := by
    rw [← kappa_mul_right g l, he, kappa_mul_left, kappa_diag t ht]
  rw [hk]
  exact ⟨ht,k,l⁻¹, by rw [← he,Subgroup.coe_inv,mul_inv_cancel_right]⟩

theorem sorted_kappa (g : G 7) : Antitone (height (kappa g)) := (svd g).1

theorem len_ext_le (g : G 7) (i : Index) (v : Vec i) :
    len (extMat i g *ᵥ v) ≤ Real.exp (kappa g i) * len v := by
  obtain ⟨ht,k,l,he⟩ := svd g
  conv_lhs => rw [he]
  rw [extMat_mul,extMat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    len_orthogonal (extMat_orthogonal i k)]
  exact (len_a_le _ ht _ _).trans_eq
    (congrArg (Real.exp (kappa g i) * ·) (len_orthogonal (extMat_orthogonal i l) v))

theorem extMat_entry_le (g : G 7) (i : Index) (I J : Face i) :
    |extMat i g I J| ≤ Real.exp (kappa g i) := by
  refine (abs_le_len ((extMat i g).col J) I).trans ?_
  rw [← Matrix.mulVec_single_one]
  refine (len_ext_le _ _ _).trans_eq ?_
  have h : len (Pi.single J 1 : Vec i) = 1 := by
    rw [← sq_eq_sq₀ (len_nonneg _) zero_le_one, len_dot, dotProduct_single_one]
    simp
  rw [h, mul_one]

theorem entry_le (g : G 7) (i j : Fin 7) : |g i j| ≤ Real.exp (kappa g 0) := by
  let f (x : Fin 7) : Fin 1 ↪o Fin 7 :=
    OrderEmbedding.ofStrictMono (fun _ => x) (by intro a b hab; omega)
  let F (x : Fin 7) : Face 0 := Set.powersetCard.ofFinEmbEquiv (f x)
  have hI (x : Fin 7) : indices (F x) = f x := Equiv.symm_apply_apply _ _
  have h := extMat_entry_le g 0 (F i) (F j)
  change |(g.val.submatrix (indices (F i)) (indices (F j))).det| ≤ _ at h
  rw [hI,hI,Matrix.det_fin_one] at h
  exact h

end KLP.Exterior
