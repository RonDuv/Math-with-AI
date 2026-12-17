import KLP.Haar.Diagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Matrix.Spectrum

/-! Sorted singular frames in dimension seven, obtained by applying the spectral
theorem to the Gram matrix and using uniqueness of positive triangular factors. -/
open Matrix KLP.Haar
noncomputable section
namespace KLP.Exterior

abbrev M := Matrix (Fin 7) (Fin 7) ℝ
abbrev K := ↥(rotations 7)
abbrev Index := Fin (7-1)

theorem orthogonal (k : K) : k.val.valᵀ * k.val.val = 1 :=
  (rotation_iff_matrix k.val).mp k.property

/-- In odd dimension either orientation of an orthogonal frame can be corrected
by a common sign on all columns. -/
theorem orient (Q : M) (hQ : Qᵀ * Q = 1) : ∃ k : K, k.val.val = Q ∨ k.val.val = -Q := by
  have hdet : Q.det * Q.det = 1 := by
    have h := congrArg Matrix.det hQ
    rw [det_mul,det_transpose,det_one] at h
    exact h
  by_cases h : Q.det = 1
  · exact ⟨⟨⟨Q, h⟩, (rotation_iff_matrix _).mpr hQ⟩, Or.inl rfl⟩
  have h' : (-Q).det = 1 := by
    have he : Q.det = -1 := by
      exact (sq_eq_one_iff.mp (show Q.det ^ 2 = 1 by rw [sq, hdet])).resolve_left h
    rw [det_neg, he, Fintype.card_fin]
    norm_num
  have hQ' : (-Q)ᵀ * (-Q) = 1 := by rw [transpose_neg, neg_mul_neg, hQ]
  exact ⟨⟨⟨-Q,h'⟩, (rotation_iff_matrix _).mpr hQ'⟩, Or.inr rfl⟩

private theorem spectral_sorted (A : M) (ha : A.IsHermitian) :
    ∃ (k : K) (u : Fin 7 → ℝ), Antitone u ∧ k.val.valᵀ * A * k.val.val = Matrix.diagonal u := by
  let V : M := ha.eigenvectorUnitary.val
  have hv : Vᵀ * V = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self ha.eigenvectorUnitary
  have hg : Vᵀ * A * V = Matrix.diagonal ha.eigenvalues := by
    have h := ha.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] at h
    exact h
  let p := Tuple.sortDesc ha.eigenvalues
  let Q := V.submatrix id p
  have hQ : Qᵀ * Q = 1 := by
    rw [show Q = V.submatrix id p from rfl, transpose_submatrix,
      ← Matrix.submatrix_mul _ _ p id p Function.bijective_id, hv, submatrix_one_equiv]
  have he : Qᵀ * A * Q = Matrix.diagonal (ha.eigenvalues ∘ p) := by
    have h := congrArg (fun X : M => X.submatrix p p) hg
    rw [Matrix.submatrix_mul _ _ p id p Function.bijective_id,
      Matrix.submatrix_mul _ _ p id id Function.bijective_id, Matrix.submatrix_id_id,
      submatrix_diagonal_equiv] at h
    rw [show Q = V.submatrix id p from rfl, transpose_submatrix]
    exact h
  obtain ⟨k,hk⟩ := orient Q hQ
  refine ⟨k, ha.eigenvalues ∘ p, Tuple.antitone_sortDesc ha.eigenvalues, ?_⟩
  rcases hk with h|h
  · rw [h,he]
  · rw [h, transpose_neg, Matrix.neg_mul, neg_mul_neg, he]

private theorem positive_gram (p : positive 7) (u : Fin 7 → ℝ) (hu : Antitone u)
    (he : p.val.valᵀ * p.val.val = Matrix.diagonal u) :
    p = a (weight p) ∧ Antitone (height (weight p)) := by
  have hl : (p⁻¹).val.valᵀ * Matrix.diagonal u = p.val.val := by
    rw [← he, ← mul_assoc, ← transpose_mul, ← SpecialLinearGroup.coe_mul,
      ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, SpecialLinearGroup.coe_one,
      transpose_one, Matrix.one_mul]
  have hp : p = a (weight p) := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with h|h|h
    · have h0 : p.val.val i j = 0 := by
        rw [← hl, Matrix.mul_diagonal, transpose_apply]
        exact mul_eq_zero_of_left ((mem_parabolic _).mp (p⁻¹).property.1 _ _ h) _
      rw [h0, a_val, Matrix.diagonal_apply_ne _ h.ne]
    · subst j
      exact (a_weight_diag p i).symm
    · have h0 : p.val.val i j = 0 := (mem_parabolic _).mp p.property.1 i j h
      rw [h0, a_val, Matrix.diagonal_apply_ne _ h.ne']
  have hu' (i : Fin 7) : (p.val i i)^2 = u i := by
    have hmat : p.val.val = Matrix.diagonal (fun j => Real.exp (height (weight p) j)) :=
      congrArg (fun q : positive 7 => q.val.val) hp
    have hgram := he
    rw [hmat, Matrix.diagonal_transpose, diagonal_mul_diagonal] at hgram
    change (p.val.val i i)^2 = _
    rw [hmat, Matrix.diagonal_apply_eq, sq]
    exact congrFun (Matrix.diagonal_injective hgram) i
  refine ⟨hp, ?_⟩
  intro i j hij
  rw [height_weight, height_weight, logDiag, logDiag]
  apply Real.log_le_log (p.property.2 j)
  exact le_of_sq_le_sq (by rw [hu', hu']; exact hu hij) (p.property.2 i).le

/-- The right singular rotation is supplied as an input frame. -/
theorem exists_singular (g : G 7) :
    ∃ (k l : K) (t : Weight 7), Antitone (height t) ∧ g * l.val = k.val * (a t).val := by
  have hh : (g.valᵀ * g.val).IsHermitian := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  obtain ⟨l, u, hu, he⟩ := spectral_sorted _ hh
  let k := kPart (g * l.val)
  let p := pPart (g * l.val)
  have hf : g * l.val = k.val * p.val := (factor _).symm
  have hp : p.val.valᵀ * p.val.val = Matrix.diagonal u := by
    have hc : (g * l.val).valᵀ * (g * l.val).val = Matrix.diagonal u := by
      rw [SpecialLinearGroup.coe_mul, transpose_mul, ← mul_assoc, mul_assoc l.val.valᵀ, he]
    rw [hf, SpecialLinearGroup.coe_mul, transpose_mul, ← mul_assoc,
      mul_assoc p.val.valᵀ, orthogonal, Matrix.mul_one] at hc
    exact hc
  obtain ⟨hp', hsort⟩ := positive_gram p u hu hp
  exact ⟨k,l,weight p,hsort,hf.trans (by rw [← hp'])⟩

end KLP.Exterior
