import KLP.Exterior.Singular
import KLP.Exterior.Reversal
import KLP.Shell.Profile

/-! The actual singular profile as a shell gauge. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

private theorem transpose_product (g h : G 7) :
    (g*h).transpose = h.transpose * g.transpose :=
  Subtype.ext (Matrix.transpose_mul _ _)

private theorem transpose_rotation (k : K) :
    k.val.transpose = (k⁻¹).val := (rotation_iff_inverse _).mp k.property

private theorem transpose_a (t : Weight 7) :
    (a t).val.transpose = (a t).val := Subtype.ext (Matrix.diagonal_transpose _)

@[simp] theorem kappa_transpose (g : G 7) : kappa g.transpose = kappa g := by
  obtain ⟨ht,k,l,he⟩ := svd g
  conv_lhs => rw [he]
  rw [transpose_product,transpose_product,transpose_rotation,transpose_rotation,transpose_a,
    kappa_mul_left,kappa_mul_right,kappa_diag _ ht]

theorem kappa_neg_diag (t : Weight 7) (ht : Antitone (height t)) :
    kappa (a (-t)).val = reverse t := by
  obtain ⟨w,hw⟩ := reverse_rotation t
  rw [← kappa_mul_right _ w, hw,kappa_mul_left, kappa_diag _ (sorted_reverse _ ht)]

theorem kappa_inv (g : G 7) (i : Index) : kappa g⁻¹ i = kappa g i.rev := by
  obtain ⟨ht,k,l,he⟩ := svd g
  conv_lhs => rw [he]
  rw [_root_.mul_inv_rev,_root_.mul_inv_rev,← Subgroup.coe_inv,← Subgroup.coe_inv,← Subgroup.coe_inv,
    ← a_neg, kappa_mul_left,kappa_mul_right,kappa_neg_diag _ ht]
  rfl

theorem gauge : KLP.Shell.Gauge kappa where
  cont := continuous_kappa
  inv := kappa_inv
  mul_le := kappa_mul_le
  entry := entry_le
  diag := ⟨0, fun t ht => by rw [kappa_diag _ ht, sub_self, norm_zero]⟩

theorem row_weight_le (g : G 7) (i : Index) :
    weight (pPart g.transpose) i ≤ kappa g i := by
  rw [← kappa_transpose g]
  exact weight_le_kappa _ _

end KLP.Exterior
