import KLP.Rows.Principal

/-! Append one column to an upper unitriangular matrix. The previously
unused columns equal the corresponding columns of the identity. -/
open KLP.Haar Matrix
set_option autoImplicit false
noncomputable section
namespace KLP.Rows

variable {d n : ℕ}

/-- Only nontrivial columns of index strictly less than j are allowed. -/
def Before (v : NCoords d) (j : ℕ) : Prop :=
  ∀ r : Root d, j ≤ r.val.2.val → v r = 0

theorem Before.col {v : NCoords d} (h : Before v n) {k : Fin d} (hk : n ≤ k.val) (i : Fin d) :
    (unipotent v).val i k = if i = k then 1 else 0 := by
  rw [unipotent_val, Matrix.add_apply, Matrix.one_apply, strict_apply]
  have hs : (if h : i < k then v ⟨(i,k),h⟩ else (0:ℝ)) = 0 := by
    split
    · rename_i hlt
      exact h ⟨(i,k),hlt⟩ hk
    · rfl
  rw [hs, add_zero]

theorem Before.mono {v : NCoords d} (h : Before v n) {m : ℕ} (hm : n ≤ m) : Before v m :=
  fun r hr => h r (hm.trans hr)

theorem Before.det {v : NCoords d} (hv : Before v n) (hn : n ≤ d) :
    (corner hn (gram v)).det = 1 := by
  rw [gram, corner_mul]
  · change (corner hn (unipotent v).val.val * (corner hn (unipotent v).val.val).transpose).det = 1
    rw [det_mul, det_transpose, det_of_isUpperTriangular (corner_upper hn _)]
    simp [unipotent_diag]
  · intro i j hj
    exact (hv.col hj _).trans (ite_eq_right (fun he => (i.isLt.trans_le hj).ne
      (congrArg Fin.val he)))

def append (j : Fin d) (v : NCoords d) (x : Fin j.val → ℝ) : NCoords d :=
  fun r => if h : r.val.2 = j then x ⟨r.val.1.val, h ▸ r.property⟩ else v r

theorem Before.append {j : Fin d} {v : NCoords d} (hv : Before v j.val) (x : Fin j.val → ℝ) :
    Before (Rows.append j v x) (j.val+1) := by
  intro r hr
  have h : r.val.2 ≠ j := by omega
  simp [Rows.append, h, hv r (by omega)]

theorem append_ne (j : Fin d) (v : NCoords d) (x : Fin j.val → ℝ)
    {k : Fin d} (hk : k ≠ j) (i : Fin d) :
    (unipotent (append j v x)).val i k = (unipotent v).val i k := by
  simp only [unipotent_val, Matrix.add_apply, strict_apply, append]
  split_ifs <;> simp_all

theorem append_lt (j : Fin d) (v : NCoords d) (x : Fin j.val → ℝ)
    {i : Fin d} (hi : i < j) :
    (unipotent (append j v x)).val i j = x ⟨i.val,hi⟩ := by
  simp [unipotent_val, hi.ne, strict_apply, hi, append]

theorem gram_append {j : Fin d} {v : NCoords d} (hv : Before v j.val)
    (x : Fin j.val → ℝ) (i k : Fin j.val) :
    gram (append j v x) (Fin.castLE j.isLt.le i) (Fin.castLE j.isLt.le k) =
      gram v (Fin.castLE j.isLt.le i) (Fin.castLE j.isLt.le k) + x i * x k := by
  let i' := Fin.castLE j.isLt.le i
  let k' := Fin.castLE j.isLt.le k
  have hi : i' < j := i.isLt
  have hk : k' < j := k.isLt
  change gram (append j v x) i' k' = gram v i' k' + x i * x k
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add (f := fun b => (unipotent v).val i' b * (unipotent v).val k' b)
      _ (Finset.mem_univ j)]
  rw [append_lt j v x hi, append_lt j v x hk, hv.col le_rfl i', ite_eq_right hi.ne,
    zero_mul, add_zero]
  apply congrArg (· + x i * x k)
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hne := (Finset.mem_erase.mp hl).1
  rw [append_ne j v x hne, append_ne j v x hne]

/-- Cholesky coordinates for the column. -/
def change (j : Fin d) (v : NCoords d) : RealMatrix j.val :=
  (corner j.isLt.le (rowP v).val.val).transpose

theorem Before.change_det {j : Fin d} {v : NCoords d} (hv : Before v j.val) :
    (change j v).det = 1 := by
  have h := hv.det j.isLt.le
  rw [gram_corner, det_mul, det_transpose] at h
  rw [change, det_transpose]
  refine (mul_self_eq_one_iff.mp h).resolve_right ?_
  rw [corner_det]
  exact ne_of_gt ((neg_neg_of_pos zero_lt_one).trans (Real.exp_pos _))

end KLP.Rows
