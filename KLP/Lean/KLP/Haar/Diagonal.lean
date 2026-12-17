import KLP.Haar.Triangular

/-! Positive diagonal matrices, prefix weights and the two triangular charts. -/

open Set Topology

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

/-- Positive determinant-one diagonal matrix with prescribed logarithmic prefixes. -/
def a (t : Weight d) : positive d := by
  let M : RealMatrix d := Matrix.diagonal fun i => Real.exp (height t i)
  have hdet : M.det = 1 := by
    rw [show M = Matrix.diagonal (fun i => Real.exp (height t i)) from rfl,
      Matrix.det_diagonal, ← Real.exp_sum, sum_height, Real.exp_zero]
  have hu : M.IsUpperTriangular := Matrix.blockTriangular_diagonal _
  refine ⟨⟨M, hdet⟩, (mem_parabolic _).mpr (fun _ _ h => hu h), fun i => ?_⟩
  change 0 < M i i
  simp [M, Real.exp_pos]

theorem a_val (t : Weight d) :
    (a t).val.val = Matrix.diagonal (fun i => Real.exp (height t i)) := rfl

@[simp] theorem a_diag (t : Weight d) (i : Fin d) :
    (a t).val i i = Real.exp (height t i) := Matrix.diagonal_apply_eq _ _

theorem a_add (s t : Weight d) : a (s + t) = a s * a t := by
  apply Subtype.ext
  apply Subtype.ext
  change (a (s + t)).val.val = (a s).val.val * (a t).val.val
  simp only [a_val, height_add, Real.exp_add, Matrix.diagonal_mul_diagonal]

@[simp] theorem a_zero (d : ℕ) : a (0 : Weight d) = 1 := by
  have h := a_add (0 : Weight d) 0
  rw [zero_add] at h
  exact left_eq_mul.mp h

@[simp] theorem a_neg (t : Weight d) : a (-t) = (a t)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← a_add, neg_add_cancel, a_zero]

@[simp] theorem weight_a (t : Weight d) : weight (a t) = t := by
  have hh : logDiag (a t) = height t := by
    funext i
    rw [logDiag, a_diag, Real.log_exp]
  funext i
  rw [weight, hh, prefix_height _ _ (by omega), extendWeight_interior]

@[simp] theorem a_weight_diag (p : positive d) (i : Fin d) :
    (a (weight p)).val i i = p.val i i := by
  rw [a_diag, height_weight, logDiag, Real.exp_log (p.property.2 i)]

theorem continuous_a (d : ℕ) : Continuous (a (d := d)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun t : Weight d => Matrix.diagonal (fun i => Real.exp (height t i)))
  exact (continuous_pi fun i => (continuous_height i).rexp).matrix_diagonal

theorem diag_of_weight_zero {p : positive d} (h : weight p = 0) (i : Fin d) :
    p.val i i = 1 := by
  rw [← a_weight_diag, h, a_zero]
  exact Matrix.one_apply_eq i

theorem of_weight_zero {p : positive d} (hp : weight p = 0) :
    unipotent (entries p.val.val) = p := unipotent_entries (diag_of_weight_zero hp)

def nAfter (p : positive d) : NCoords d :=
  entries ((a (weight p))⁻¹ * p).val.val

def nBefore (p : positive d) : NCoords d :=
  entries (p * (a (weight p))⁻¹).val.val

@[simp] theorem a_nAfter (p : positive d) :
    a (weight p) * unipotent (nAfter p) = p := by
  have he : weight ((a (weight p))⁻¹ * p) = 0 := by simp [weight_mul]
  rw [nAfter, of_weight_zero he, mul_inv_cancel_left]

@[simp] theorem nBefore_a (p : positive d) :
    unipotent (nBefore p) * a (weight p) = p := by
  have he : weight (p * (a (weight p))⁻¹) = 0 := by simp [weight_mul]
  rw [nBefore, of_weight_zero he, inv_mul_cancel_right]

@[simp] theorem nAfter_a_mul (t : Weight d) (v : NCoords d) :
    nAfter (a t * unipotent v) = v := by
  simp only [nAfter, weight_mul, weight_a, weight_unipotent, add_zero,
    inv_mul_cancel_left, entries_unipotent]

@[simp] theorem nBefore_mul_a (t : Weight d) (v : NCoords d) :
    nBefore (unipotent v * a t) = v := by
  simp only [nBefore, weight_mul, weight_a, weight_unipotent, zero_add,
    mul_inv_cancel_right, entries_unipotent]

theorem continuous_entryMap (d : ℕ) :
    Continuous (fun p : positive d => entries p.val.val) :=
  (continuous_entries d).comp (continuous_subtype_val.comp continuous_subtype_val)

theorem continuous_nAfter (d : ℕ) : Continuous (nAfter (d := d)) :=
  (continuous_entryMap d).comp (((continuous_a d).comp (continuous_weight d)).inv.mul continuous_id)

theorem continuous_nBefore (d : ℕ) : Continuous (nBefore (d := d)) :=
  (continuous_entryMap d).comp (continuous_id.mul ((continuous_a d).comp (continuous_weight d)).inv)

/-- Left-Haar coordinates on P. -/
def an (d : ℕ) : Weight d × NCoords d ≃ₜ positive d where
  toFun x := a x.1 * unipotent x.2
  invFun p := (weight p, nAfter p)
  left_inv x := by simp [weight_mul]
  right_inv := a_nAfter
  continuous_toFun := ((continuous_a d).comp continuous_fst).mul
    ((continuous_unipotent d).comp continuous_snd)
  continuous_invFun := (continuous_weight d).prodMk (continuous_nAfter d)

/-- Right-Haar coordinates on P. -/
def na (d : ℕ) : Weight d × NCoords d ≃ₜ positive d where
  toFun x := unipotent x.2 * a x.1
  invFun p := (weight p, nBefore p)
  left_inv x := by simp [weight_mul]
  right_inv := nBefore_a
  continuous_toFun := ((continuous_unipotent d).comp continuous_snd).mul
    ((continuous_a d).comp continuous_fst)
  continuous_invFun := (continuous_weight d).prodMk (continuous_nBefore d)

end KLP.Haar
