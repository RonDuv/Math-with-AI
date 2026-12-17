import KLP.Arithmetic.Bands

/-! The additive lattice is full and closed under multiplication. -/
noncomputable section
namespace KLP.Arithmetic
open Matrix Module

def vectors (p : J) := band p.1 (b p.2)

theorem vectors_li : LinearIndependent ℝ vectors := by
  apply Fintype.linearIndependent_iff.mpr
  intro r hr
  rintro ⟨i,j⟩
  refine Fintype.linearIndependent_iff.mp b_linearIndependent (fun t => r (i,t)) ?_ j
  have h := congrArg (slice i) hr
  rw [Fintype.sum_prod_type, map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa only [map_sum, map_smul, vectors, slice_band, ite_true] using h
  · intro k _ hk
    simp only [map_sum, map_smul, vectors, slice_band, ite_eq_right (Ne.symm hk),
      smul_zero, Finset.sum_const_zero]
  · simp

def matrixBasis : Basis J ℝ M := basisOfLinearIndependentOfCardEqFinrank vectors_li
  (by rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod])

theorem matrixBasis_apply (p : J) : matrixBasis p = band p.1 (b p.2) := by
  rw [matrixBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

def orderLattice := integral matrixBasis

theorem band_mem (i : I) {x : V} (hx : x ∈ D) : band i x ∈ orderLattice := by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  rw [map_sum]
  refine orderLattice.sum_mem fun j _ => ?_
  rw [map_zsmul]
  refine orderLattice.smul_mem _ ?_
  exact Submodule.subset_span ⟨(i,j), matrixBasis_apply _⟩

theorem slice_mem {X : M} (hx : X ∈ orderLattice) (i : I) : slice i X ∈ D := by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (show X ∈ Submodule.span ℤ (Set.range matrixBasis) from hx)
  rw [map_sum]
  refine D.sum_mem fun p _ => ?_
  rw [map_zsmul, matrixBasis_apply, slice_band]
  apply D.smul_mem
  split
  · exact b_mem _
  · exact D.zero_mem

theorem one_mem : (1 : M) ∈ orderLattice := by
  have h : band 0 (1 : V) = 1 := by
    ext i j
    rw [band_apply, Matrix.one_apply, add_zero]
    simp [eq_comm]
  rw [← h]
  exact band_mem _ D_one

theorem mul_mem {A B : M} (ha : A ∈ orderLattice) (hb : B ∈ orderLattice) :
    A * B ∈ orderLattice := by
  rw [← sum_band A, ← sum_band B, Finset.sum_mul]
  refine orderLattice.sum_mem fun i _ => ?_
  rw [Finset.mul_sum]
  refine orderLattice.sum_mem fun j _ => ?_
  rw [band_mul]
  exact band_mem _ (D.smul_mem _ (D_mul (slice_mem ha i) (shift_mem _ _ (slice_mem hb j))))

end KLP.Arithmetic
