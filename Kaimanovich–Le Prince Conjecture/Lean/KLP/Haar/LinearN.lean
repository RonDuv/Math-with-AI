import KLP.Haar.RootSum
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Determinant

/-! Determinants of the linear parts of triangular multiplication in the
strictly upper coordinates. Left multiplication is upper triangular, right
multiplication lower triangular, in the same lexicographic order. -/

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

def preMul (p : positive d) : NCoords d →ₗ[ℝ] NCoords d where
  toFun v := entries (p.val.val * strict v)
  map_add' v w := by rw [strict_add, Matrix.mul_add, entries_add]
  map_smul' r v := by rw [strict_smul, Matrix.mul_smul, entries_smul]; rfl

def postMul (p : positive d) : NCoords d →ₗ[ℝ] NCoords d where
  toFun v := entries (strict v * p.val.val)
  map_add' v w := by rw [strict_add, Matrix.add_mul, entries_add]
  map_smul' r v := by rw [strict_smul, Matrix.smul_mul, entries_smul]; rfl

theorem entries_preMul (p : positive d) (v : NCoords d) :
    entries (p * unipotent v).val.val = entries p.val.val + preMul p v := by
  change entries (p.val.val * (1 + strict v)) = _
  rw [Matrix.mul_add, Matrix.mul_one, entries_add]
  rfl

theorem entries_postMul (p : positive d) (v : NCoords d) :
    entries (unipotent v * p).val.val = entries p.val.val + postMul p v := by
  change entries ((1 + strict v) * p.val.val) = _
  rw [Matrix.add_mul, Matrix.one_mul, entries_add]
  rfl

theorem entries_preMul_a (t : Weight d) (p : positive d) :
    entries (a t * p).val.val = preMul (a t) (entries p.val.val) := by
  funext r
  change ((a t).val.val * p.val.val) r.val.1 r.val.2 =
    ((a t).val.val * strict (entries p.val.val)) r.val.1 r.val.2
  simp only [a_val, Matrix.diagonal_mul, strict_apply, dite_eq_left r.property, entries]

theorem entries_postMul_a (t : Weight d) (p : positive d) :
    entries (p * a t).val.val = postMul (a t) (entries p.val.val) := by
  funext r
  change (p.val.val * (a t).val.val) r.val.1 r.val.2 =
    (strict (entries p.val.val) * (a t).val.val) r.val.1 r.val.2
  simp only [a_val, Matrix.mul_diagonal, strict_apply, dite_eq_left r.property, entries]

private theorem strict_single (r : Root d) :
    strict (Pi.single r 1) = Matrix.single r.val.1 r.val.2 (1 : ℝ) := by
  ext i j
  by_cases h : i < j
  · simp only [strict_apply, dite_eq_left h, Pi.single_apply, Matrix.single_apply,
      Subtype.ext_iff, Prod.ext_iff]
    simp [eq_comm]
  · have hne : ¬ (r.val.1 = i ∧ r.val.2 = j) := by
      rintro ⟨rfl, rfl⟩
      exact h r.property
    simp only [strict_apply, dite_eq_right h, Matrix.single_apply, ite_eq_right hne]

private theorem det_lex {M : Matrix (Root d) (Root d) ℝ}
    (h : ∀ r s, toLex s.val < toLex r.val → M r s = 0) :
    M.det = ∏ r, M r r := by
  let _ : LinearOrder (Root d) :=
    LinearOrder.lift' (fun r : Root d => toLex r.val) (toLex.injective.comp Subtype.val_injective)
  apply Matrix.det_of_isUpperTriangular
  exact fun {r s} hrs => h r s hrs

theorem det_preMul (p : positive d) :
    LinearMap.det (preMul p) = Real.exp (∑ i, weight p i) := by
  rw [← LinearMap.det_toMatrix', ← prod_first_diag p]
  have h (r s : Root d) (hrs : toLex s.val < toLex r.val) :
      (LinearMap.toMatrix' (preMul p)) r s = 0 := by
    rw [LinearMap.toMatrix'_apply]
    change (p.val.val * strict (Pi.single s 1)) r.val.1 r.val.2 = 0
    rw [strict_single]
    by_cases h : r.val.2 = s.val.2
    · rw [h, Matrix.mul_single_apply_same, mul_one]
      have hl := (Prod.Lex.toLex_lt_toLex.mp hrs).resolve_right
        (fun he => he.2.ne h.symm)
      exact (mem_parabolic _).mp p.property.1 _ _ hl
    · exact Matrix.mul_single_apply_of_ne _ _ _ _ _ h _
  rw [det_lex h]
  refine Finset.prod_congr rfl fun r _ => ?_
  change (p.val.val * strict (Pi.single r 1)) r.val.1 r.val.2 = _
  rw [strict_single, Matrix.mul_single_apply_same, mul_one]

theorem det_postMul (p : positive d) :
    LinearMap.det (postMul p) = Real.exp (-(∑ i, weight p i)) := by
  rw [← LinearMap.det_toMatrix', ← prod_second_diag p, ← Matrix.det_transpose]
  have h (r s : Root d) (hrs : toLex s.val < toLex r.val) :
      (LinearMap.toMatrix' (postMul p)).transpose r s = 0 := by
    rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply]
    change (strict (Pi.single r 1) * p.val.val) s.val.1 s.val.2 = 0
    rw [strict_single]
    by_cases h : s.val.1 = r.val.1
    · rw [h, Matrix.single_mul_apply_same, one_mul]
      have hl := ((Prod.Lex.toLex_lt_toLex.mp hrs).resolve_left (fun h' => h'.ne h)).2
      exact (mem_parabolic _).mp p.property.1 _ _ hl
    · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _
  rw [det_lex h]
  refine Finset.prod_congr rfl fun r _ => ?_
  change (strict (Pi.single r 1) * p.val.val) r.val.1 r.val.2 = _
  rw [strict_single, Matrix.single_mul_apply_same, one_mul]

end KLP.Haar
