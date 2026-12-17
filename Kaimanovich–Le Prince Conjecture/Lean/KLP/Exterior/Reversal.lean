import KLP.Exterior.Spectral
import Mathlib.Tactic.FinCases

/-! The inverse of a sorted diagonal is put back in decreasing order
by reversing all seven coordinates. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

def reverse (t : Weight 7) : Weight 7 := fun i => t i.rev

theorem height_reverse (t : Weight 7) (i : Fin 7) :
    height (reverse t) i = height (-t) i.rev := by
  fin_cases i <;> norm_num [height, extendWeight, reverse, Fin.val_rev] <;> ring

theorem height_neg (t : Weight 7) (i : Fin 7) :
    height (-t) i = -height t i := by
  have h := height_add (-t) t i
  rw [neg_add_cancel] at h
  have hz : height (0 : Weight 7) i = 0 := by
    have hz := height_add (0 : Weight 7) 0 i
    rw [zero_add] at hz
    exact left_eq_add.mp hz
  exact eq_neg_of_add_eq_zero_left (h.symm.trans hz)

theorem sorted_reverse (t : Weight 7) (ht : Antitone (height t)) :
    Antitone (height (reverse t)) := by
  intro i j hij
  rw [height_reverse,height_reverse,height_neg,height_neg]
  exact neg_le_neg (ht (Fin.rev_anti hij))

theorem reverse_rotation (t : Weight 7) :
    ∃ w : K, (a (-t)).val * w.val = w.val * (a (reverse t)).val := by
  let p : Equiv.Perm (Fin 7) := Fin.revPerm
  let Q := (1 : M).submatrix id p
  have hQ : Qᵀ * Q = 1 := by
    rw [show Q = (1 : M).submatrix id p from rfl, transpose_submatrix,
      ← Matrix.submatrix_mul _ _ p id p Function.bijective_id, Matrix.transpose_one, Matrix.one_mul,
      submatrix_one_equiv]
  have he : (a (-t)).val.val * Q = Q * (a (reverse t)).val.val := by
    ext i j
    rw [a_val,a_val,Matrix.diagonal_mul,Matrix.mul_diagonal,height_reverse]
    by_cases h : i = p j
    · subst i
      exact mul_comm _ _
    · have h0 : Q i j = 0 := Matrix.one_apply_ne h
      rw [h0,mul_zero,zero_mul]
  obtain ⟨w,hw⟩ := orient Q hQ
  refine ⟨w, Subtype.ext ?_⟩
  change (a (-t)).val.val * w.val.val = w.val.val * (a (reverse t)).val.val
  rcases hw with h | h
  · rw [h,he]
  · rw [h,Matrix.mul_neg, Matrix.neg_mul, he]

end KLP.Exterior
