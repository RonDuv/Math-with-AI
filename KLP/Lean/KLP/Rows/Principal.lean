import KLP.Haar.RootSum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Initial row volumes from positive QR of the transpose. -/
open KLP.Haar Matrix
set_option autoImplicit false
noncomputable section
namespace KLP.Rows

variable {d n : ℕ}

def corner (h : n ≤ d) (M : RealMatrix d) : RealMatrix n :=
  M.submatrix (Fin.castLE h) (Fin.castLE h)

@[simp] theorem corner_apply (h : n ≤ d) (M : RealMatrix d) (i j : Fin n) :
    corner h M i j = M (Fin.castLE h i) (Fin.castLE h j) := rfl

def rowP (v : NCoords d) : positive d := pPart (unipotent v).val.transpose

def rows (v : NCoords d) : Weight d := weight (rowP v)

def gram (v : NCoords d) : RealMatrix d :=
  (unipotent v).val.val * (unipotent v).val.val.transpose

theorem gram_factor (v : NCoords d) :
    gram v = (rowP v).val.val.transpose * (rowP v).val.val := by
  let g := (unipotent v).val.transpose
  have he : g.val = (kPart g).val.val * (pPart g).val.val :=
    congrArg Subtype.val (factor g).symm
  have hk := (rotation_iff_matrix (kPart g).val).mp (kPart g).property
  change g.val.transpose * g.val = (pPart g).val.val.transpose * (pPart g).val.val
  rw [he, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (kPart g).val.val.transpose,
    hk, Matrix.one_mul]

theorem sum_first (h : n ≤ d) (f : Fin d → ℝ) (hf : ∀ k, n ≤ k.val → f k = 0) :
    (∑ i, f (Fin.castLE h i)) = ∑ i, f i := by
  refine Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn
    (fun _ _ => Finset.mem_univ _) (fun k _ hk => hf k ?_) (fun _ _ => rfl)
  by_contra! hl
  exact hk ⟨⟨k.val,hl⟩, Finset.mem_univ _, rfl⟩

theorem corner_mul (h : n ≤ d) (A B : RealMatrix d)
    (ha : ∀ (i : Fin n) (j : Fin d), n ≤ j.val → A (Fin.castLE h i) j = 0) :
    corner h (A * B) = corner h A * corner h B := by
  ext i j
  simp only [corner_apply, Matrix.mul_apply]
  apply Eq.symm
  exact sum_first h (fun k => A (Fin.castLE h i) k * B k (Fin.castLE h j))
    (fun k hk => by rw [ha i k hk, zero_mul])

theorem corner_upper (h : n ≤ d) (p : positive d) :
    (corner h p.val.val).IsUpperTriangular := by
  intro i j hij
  exact (mem_parabolic _).mp p.property.1 _ _ ((Fin.castLE_lt_castLE_iff _).mpr hij)

theorem corner_det (h : n ≤ d) (p : positive d) :
    (corner h p.val.val).det = Real.exp (prefixSum (logDiag p) n) := by
  rw [det_of_isUpperTriangular (corner_upper h p)]
  have hsum : prefixSum (logDiag p) n = ∑ i, logDiag p (Fin.castLE h i) := by
    rw [prefixSum, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hn := Finset.mem_range.mp hk
    simp only [dite_eq_left (hn.trans_le h), dite_eq_left hn]
    rfl
  rw [hsum, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => (Real.exp_log (p.property.2 _)).symm

theorem gram_corner (h : n ≤ d) (v : NCoords d) :
    corner h (gram v) =
      (corner h (rowP v).val.val).transpose * corner h (rowP v).val.val := by
  rw [gram_factor, corner_mul]
  · rfl
  intro i j hj
  rw [Matrix.transpose_apply]
  exact (mem_parabolic _).mp (rowP v).property.1 _ _ (i.isLt.trans_le hj)

theorem gram_det (h : n ≤ d) (v : NCoords d) :
    (corner h (gram v)).det = Real.exp (2 * prefixSum (logDiag (rowP v)) n) := by
  rw [gram_corner, det_mul, det_transpose, corner_det, two_mul, Real.exp_add]

theorem gram_rows (i : Fin (d-1)) (v : NCoords d) :
    (corner (show i.val + 1 ≤ d by omega) (gram v)).det =
      Real.exp (2 * rows v i) := by
  rw [gram_det]
  rfl

theorem continuous_rows (d : ℕ) : Continuous (rows (d := d)) := by
  refine (continuous_weight d).comp ((continuous_pPart d).comp ?_)
  apply Continuous.subtype_mk
  exact (continuous_const.add (continuous_strict d)).matrix_transpose

end KLP.Rows
