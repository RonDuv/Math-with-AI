import KLP.Haar.Parabolic
import KLP.Haar.Rotations
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Existence of QR factorization with positive diagonal by a sign adjustment
of the Gram–Schmidt orthonormal basis. -/

open Set InnerProductSpace
open scoped QuotientGroup

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private theorem gram_columns (g : G d) :
    ∃ Q : Mat d, Q.transpose * Q = 1 ∧ (Q.transpose * g.val).IsUpperTriangular := by
  let f (i : Fin d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => g j i)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) :=
    finrank_euclideanSpace
  let b := gramSchmidtOrthonormalBasis hdim f
  let Q : Mat d := Matrix.of fun i j => b j i
  refine ⟨Q, ?_, ?_⟩
  · ext i j
    simpa only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, PiLp.inner_apply, Real.inner_apply] using
      orthonormal_iff_ite.mp b.orthonormal i j
  · intro i j hij
    simpa only [Q, b, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      PiLp.inner_apply, Real.inner_apply] using
      gramSchmidtOrthonormalBasis_inv_triangular hdim f (show j < i from hij)

private theorem det_square {Q : Mat d} (hQ : Q.transpose * Q = 1) :
    Q.det * Q.det = 1 := by
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
    congrArg Matrix.det hQ

private theorem positive_QR_matrix (g : G d) :
    ∃ Q : Mat d, Q.transpose * Q = 1 ∧ (Q.transpose * g.val).IsUpperTriangular ∧
      ∀ i, 0 < (Q.transpose * g.val) i i := by
  obtain ⟨R, hR, hT⟩ := gram_columns g
  let T := R.transpose * g.val
  have hTdet : T.det ≠ 0 := by
    rw [show T = R.transpose * g.val from rfl, Matrix.det_mul, Matrix.det_transpose,
      g.det_coe, mul_one]
    exact left_ne_zero_of_mul_eq_one (det_square hR)
  have hnz : ∀ i, T i i ≠ 0 := (Matrix.IsUpperTriangular.det_ne_zero_iff hT).mp hTdet
  let c (i : Fin d) : ℝ := if T i i < 0 then -1 else 1
  have hc (i : Fin d) : c i * c i = 1 := by unfold c; split <;> simp
  have hp (i : Fin d) : 0 < c i * T i i := by
    rcases (hnz i).lt_or_gt with h | h
    · simp [c, h]
    · simpa [c, not_lt.mpr h.le] using h
  refine ⟨R * Matrix.diagonal c, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ R.transpose R, hR, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    simp only [hc, Matrix.diagonal_one]
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    exact (Matrix.blockTriangular_diagonal c).mul hT
  · intro i
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.diagonal_mul]
    exact hp i

/-- Positive-diagonal QR. The determinant of the orthogonal factor is positive by
the triangular determinant formula and hence equals one. -/
theorem exists_rotation_positive (g : G d) :
    ∃ k : rotations d, (k : G d)⁻¹ * g ∈ positive d := by
  obtain ⟨Q, hQ, hT, hp⟩ := positive_QR_matrix g
  have hd : 0 < Q.det := by
    have h : 0 < (Q.transpose * g.val).det := by
      rw [Matrix.det_of_isUpperTriangular hT]
      exact Finset.prod_pos (fun i _ => hp i)
    rwa [Matrix.det_mul, Matrix.det_transpose, g.det_coe, mul_one] at h
  have hdet : Q.det = 1 :=
    (mul_self_eq_one_iff.mp (det_square hQ)).resolve_right
      (ne_of_gt ((neg_neg_of_pos zero_lt_one).trans hd))
  let k : G d := ⟨Q, hdet⟩
  have hk : Rotation k := (rotation_iff_matrix k).mpr hQ
  refine ⟨⟨k, hk⟩, ?_⟩
  change k⁻¹ * g ∈ positive d
  rw [← (rotation_iff_inverse k).mp hk, mem_positive, mem_parabolic]
  exact ⟨fun _ _ hij => hT hij, hp⟩

theorem flagProj_surjective (d : ℕ) : Function.Surjective (flagProj (d := d)) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k, hk⟩ := exists_rotation_positive g
  exact ⟨k, QuotientGroup.eq.mpr hk.1⟩

theorem flags_compact (d : ℕ) : CompactSpace (Flags d) :=
  (flagProj_surjective d).compactSpace (continuous_flagProj d)

end KLP.Haar
