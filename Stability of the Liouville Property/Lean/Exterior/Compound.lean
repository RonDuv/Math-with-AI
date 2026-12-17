module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The representation by all minors

The block of minors of size n is obtained by taking the matrix of
the map of the nth exterior power in the basis from the standard basis.
-/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Set.powersetCard
noncomputable section

variable {ι : Type*} [LinearOrder ι] {R S : Type*} [CommRing R] [CommRing S]

/-- Minor block, with a transposed indexing convention inside the determinant. -/
def minorBlock (n : ℕ) (M : Matrix ι ι R) :
    Matrix (Set.powersetCard ι n) (Set.powersetCard ι n) R :=
  Matrix.of fun s t => (Matrix.of fun i j =>
    M (ofFinEmbEquiv.symm s j) (ofFinEmbEquiv.symm t i)).det

/-- Direct sum of all exterior powers, indexed by subsets. -/
def compound (M : Matrix ι ι R) : Matrix (Finset ι) (Finset ι) R :=
  Matrix.of fun s t => if h : t.card = s.card then
    minorBlock s.card M ⟨s, rfl⟩ ⟨t, h⟩ else 0

theorem compound_eq_zero_of_card_ne (M : Matrix ι ι R) {s t : Finset ι}
    (h : t.card ≠ s.card) : compound M s t = 0 := by
  simp [compound, h]

theorem compound_apply (M : Matrix ι ι R) {n : ℕ} (s t : Set.powersetCard ι n) :
    compound M s.val t.val = minorBlock n M s t := by
  rcases s with ⟨s, hs⟩
  change s.card = n at hs
  subst n
  rcases t with ⟨t, ht⟩
  change t.card = s.card at ht
  simp [compound, ht]

theorem compound_map (f : R →+* S) (M : Matrix ι ι R) :
    (compound M).map f = compound (M.map f) := by
  ext s t
  by_cases h : t.card = s.card
  · simp only [Matrix.map_apply, compound, Matrix.of_apply, dite_eq_left h, minorBlock]
    rw [f.map_det]
    rfl
  · simp only [Matrix.map_apply, compound_eq_zero_of_card_ne _ h, map_zero]

theorem minorBlock_diagonal (n : ℕ) (d : ι → R) :
    minorBlock n (diagonal d) = diagonal (fun s : Set.powersetCard ι n => ∏ i ∈ s.val, d i) := by
  ext s t
  rw [diagonal_apply]
  by_cases h : s = t
  · subst t
    rw [ite_eq_left rfl]
    let u := ofFinEmbEquiv.symm s
    have he : Matrix.of (fun i j => diagonal d (u j) (u i)) =
        diagonal (fun i => d (u i)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [diagonal_apply, hij, Ne.symm hij]
    change (Matrix.of (fun i j => diagonal d (u j) (u i))).det = _
    rw [he, det_diagonal]
    have hs : Finset.univ.map u.toEmbedding = s.val :=
      Finset.map_orderEmbOfFin_univ s.val s.prop
    conv_rhs => rw [← hs, Finset.prod_map]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨i, his, hit⟩ := (exists_mem_notMem_iff_ne s t).mp h
    obtain ⟨k, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr his
    apply Matrix.det_eq_zero_of_column_eq_zero k
    intro j
    have hij : ofFinEmbEquiv.symm s k ≠ ofFinEmbEquiv.symm t j := by
      intro he
      apply hit
      exact (mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨j, he.symm⟩
    simp [diagonal_apply, hij]

theorem compound_diagonal (d : ι → R) :
    compound (diagonal d) = diagonal (fun s : Finset ι => ∏ i ∈ s, d i) := by
  ext s t
  by_cases h : t.card = s.card
  · rw [compound_apply (diagonal d) (⟨s, rfl⟩ : Set.powersetCard ι s.card) ⟨t, h⟩,
      minorBlock_diagonal, diagonal_apply, diagonal_apply]
    simp [Subtype.ext_iff]
  · have hne : s ≠ t := fun e => h (congrArg Finset.card e.symm)
    simp [compound_eq_zero_of_card_ne _ h, hne]

@[simp] theorem compound_one : compound (1 : Matrix ι ι R) = 1 := by
  rw [← diagonal_one, compound_diagonal]
  simp

variable [Fintype ι]

theorem minorBlock_eq_toMatrix (n : ℕ) (M : Matrix ι ι R) :
    minorBlock n M = LinearMap.toMatrix ((Pi.basisFun R ι).exteriorPower n)
      ((Pi.basisFun R ι).exteriorPower n) (exteriorPower.map n M.toLin') := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply]
  have he := congrFun
    (exteriorPower.map_comp_ιMulti_family (n := n) (Pi.basisFun R ι) M.toLin') t
  simp only [Function.comp_apply] at he
  rw [he, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  simp [minorBlock, Module.Basis.coord_apply, Matrix.col_apply]

theorem minorBlock_mul (n : ℕ) (M N : Matrix ι ι R) :
    minorBlock n (M * N) = minorBlock n M * minorBlock n N := by
  simp only [minorBlock_eq_toMatrix, Matrix.toLin'_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _

theorem compound_mul (M N : Matrix ι ι R) :
    compound (M * N) = compound M * compound N := by
  ext s t
  rw [Matrix.mul_apply]
  by_cases h : t.card = s.card
  · have e : ∑ u : Finset ι, compound M s u * compound N u t =
        ∑ u : Set.powersetCard ι s.card, compound M s u.val * compound N u.val t := by
      let b := Finset.univ.filter fun u : Finset ι => u.card = s.card
      have hb : ∀ u, u ∈ b ↔ u ∈ Set.powersetCard ι s.card := by
        intro u
        simp only [b, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      refine Eq.trans ?_ (Finset.sum_subtype b hb (fun u => compound M s u * compound N u t))
      symm
      apply Fintype.sum_subset
      intro u hu
      exact (hb u).mpr (by
        change u.card = s.card
        by_contra he
        exact hu (by rw [compound_eq_zero_of_card_ne _ he, zero_mul]))
    rw [e, compound_apply _ (⟨s, rfl⟩ : Set.powersetCard ι s.card) ⟨t, h⟩,
      minorBlock_mul, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro u _
    rw [compound_apply M (⟨s, rfl⟩ : Set.powersetCard ι s.card) u,
      compound_apply N u (⟨t, h⟩ : Set.powersetCard ι s.card)]
  · rw [compound_eq_zero_of_card_ne _ h]
    symm
    apply Finset.sum_eq_zero
    intro u _
    by_cases he : u.card = s.card
    · rw [compound_eq_zero_of_card_ne N (show t.card ≠ u.card from fun e => h (e.trans he)),
        mul_zero]
    · rw [compound_eq_zero_of_card_ne M he, zero_mul]

end

end LiouvilleProblem.Exterior
