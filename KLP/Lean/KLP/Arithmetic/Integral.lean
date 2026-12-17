import KLP.Arithmetic.BandBasis
import KLP.Arithmetic.Inert

/-! Reduction modulo the cyclic generator. -/
noncomputable section
namespace KLP.Arithmetic
open Matrix Module

def coeff (A : M) (ha : A ∈ orderLattice) (i : I) : RR := ⟨slice i A, slice_mem ha i⟩

theorem reduce_product {A B : M} (ha : A ∈ orderLattice) (hb : B ∈ orderLattice) :
    reduce (coeff (A*B) (mul_mem ha hb) 0) =
      reduce (coeff A ha 0 * coeff B hb 0) := by
  have h : coeff (A*B) (mul_mem ha hb) 0 =
      ∑ i : I, carry i (-i) • (coeff A ha i * cyclic i (coeff B hb (-i))) := by
    apply R.subtype_injective
    rw [map_sum]
    simp only [map_zsmul, map_mul]
    exact diagonal_product A B
  rw [h, map_sum, Finset.sum_eq_single (0:I)]
  · rw [carry_diag, ite_eq_left rfl, neg_zero, cyclic_zero, one_smul]
  · intro i _ hi
    rw [carry_diag, ite_eq_right hi, map_zsmul, zsmul_eq_mul, Int.cast_ofNat, char_two, zero_mul]
  · simp

end KLP.Arithmetic
