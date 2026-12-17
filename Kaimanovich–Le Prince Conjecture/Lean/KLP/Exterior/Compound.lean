import KLP.Haar.Diagonal
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Compound matrices and prefix exterior vectors in the ordered exterior basis.
The Cauchy–Binet identity follows from functoriality of exterior powers. -/
open Matrix KLP.Haar Module Set
noncomputable section
namespace KLP.Exterior

abbrev Faces (d r : ℕ) := ↥(Set.powersetCard (Fin d) r)

variable {d e f r : ℕ}

def indices (I : Faces d r) : Fin r ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm I

def initial (h : r ≤ d) : Faces d r := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb h)

@[simp] theorem indices_initial (h : r ≤ d) :
    indices (initial h) = Fin.castLEOrderEmb h := Equiv.symm_apply_apply _ _

theorem noninitial {I : Faces d r} {h : r ≤ d} (hi : I ≠ initial h) :
    ∃ i : Fin r, r ≤ (indices I i).val := by
  obtain ⟨u,hu,hu'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I (initial h)).mp hi
  obtain ⟨i,he⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I u).mpr hu
  refine ⟨i, ?_⟩
  change indices I i = u at he
  rw [he]
  by_contra! hn
  apply hu'
  apply (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (initial h) u).mp
  refine ⟨⟨u.val, hn⟩, ?_⟩
  change indices (initial h) _ = _
  rw [indices_initial]
  rfl

theorem indices_lb (I : Faces d r) (i : Fin r) : i.val ≤ (indices I i).val := by
  obtain ⟨n,hn⟩ := i
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := (indices I).strictMono
      (show (⟨n,Nat.lt_of_succ_lt hn⟩ : Fin r) < ⟨n+1,hn⟩ from Nat.lt_succ_self n)
    exact (Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hn)).trans_lt h))

def compound (r : ℕ) (A : Matrix (Fin d) (Fin e) ℝ) : Matrix (Faces d r) (Faces e r) ℝ :=
  Matrix.of fun I J => (A.submatrix (indices I) (indices J)).det

theorem compound_apply (r : ℕ) (A : Matrix (Fin d) (Fin e) ℝ) (I J) :
    compound r A I J = (A.submatrix (indices I) (indices J)).det := rfl

private theorem compound_as_map (r : ℕ) (A : Matrix (Fin d) (Fin e) ℝ) :
    compound r A = LinearMap.toMatrix ((Pi.basisFun ℝ (Fin e)).exteriorPower r)
      ((Pi.basisFun ℝ (Fin d)).exteriorPower r) (exteriorPower.map r A.toLin') := by
  ext I J
  rw [compound_apply, LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti,
    ← det_transpose (A.submatrix _ _)]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Function.comp_apply, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
    Basis.coord_apply, Pi.basisFun_repr]
  rfl

theorem compound_mul (r : ℕ) (A : Matrix (Fin d) (Fin e) ℝ) (B : Matrix (Fin e) (Fin f) ℝ) :
    compound r (A * B) = compound r A * compound r B := by
  rw [compound_as_map, Matrix.toLin'_mul, exteriorPower.map_comp, compound_as_map,
    compound_as_map, ← LinearMap.toMatrix_comp]

theorem compound_transpose (r : ℕ) (A : Matrix (Fin d) (Fin e) ℝ) :
    compound r Aᵀ = (compound r A)ᵀ := by
  ext I J
  rw [Matrix.transpose_apply, compound_apply, compound_apply,
    ← Matrix.transpose_submatrix, Matrix.det_transpose]

@[simp] theorem compound_one (r d : ℕ) : compound r (1 : RealMatrix d) = 1 := by
  rw [compound_as_map, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

theorem compound_diagonal (r : ℕ) (u : Fin d → ℝ) :
    compound r (Matrix.diagonal u) =
      Matrix.diagonal (fun I : Faces d r => ∏ i : Fin r, u (indices I i)) := by
  ext I J
  rw [compound_apply]
  by_cases h : I = J
  · subst J
    rw [Matrix.submatrix_diagonal _ _ (indices I).injective, det_diagonal, diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨v,hv,hv'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp h
    obtain ⟨i,he⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I v).mpr hv
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne]
    intro he'
    exact hv' ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J v).mp
      ⟨j, he'.symm.trans he⟩)

theorem compound_orthogonal (r : ℕ) (k : rotations d) :
    (compound r k.val.val)ᵀ * compound r k.val.val = 1 := by
  rw [← compound_transpose, ← compound_mul, (rotation_iff_matrix _).mp k.property, compound_one]

theorem continuous_compound (r : ℕ) :
    Continuous (compound r (d := d) (e := e)) := by
  apply continuous_matrix
  intro I J
  exact (continuous_matrix fun i j => continuous_id.matrix_elem (indices I i) (indices J j)).matrix_det

end KLP.Exterior
