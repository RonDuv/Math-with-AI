import KLP.Arithmetic.Compact
import KLP.Arithmetic.Descent
import KLP.Arithmetic.Integral

/-!
A cocompact arithmetic subgroup of SL(7,ℝ), from Gaussian periods of conductor 29
and a cyclic generator whose seventh power is two. The proof uses no classification
of lattices, structure theorem for division algebras, or compactness criterion for
spaces of lattices.
-/
noncomputable section
namespace KLP
open scoped QuotientGroup Matrix.Norms.Elementwise
namespace Arithmetic

private theorem divisible {A : M} (ha : A ∈ orderLattice)
    (hz : reduce (coeff A ha 0) = 0) :
    ∃ y ∈ D, slice 0 A = (2:ℤ) • y := by
  obtain ⟨y, hy⟩ := (reduce_eq_zero _).mp hz
  refine ⟨y.val, y.property, ?_⟩
  rw [zsmul_eq_mul, Int.cast_ofNat]
  exact congrArg (fun z : RR => z.val) hy

/-- A shortest nonzero left annihilator is nonzero after reduction. -/
private theorem left_primitive {A B : M} (ha : A ∈ orderLattice) (hn : A ≠ 0)
    (he : A * B = 0) :
    ∃ X : M, ∃ hx : X ∈ orderLattice,
      X ≠ 0 ∧ X * B = 0 ∧ reduce (coeff X hx 0) ≠ 0 := by
  obtain ⟨X, hx, ⟨h0, he'⟩, hm⟩ := shortest ha (P := fun T => T ≠ 0 ∧ T * B = 0) ⟨hn, he⟩
  refine ⟨X, hx, h0, he', ?_⟩
  intro hz
  obtain ⟨U, hu, hf⟩ := (divide hx (divisible hx hz)).1
  have hu0 : U ≠ 0 := fun hu0 => h0 (by rw [← hf, hu0, mul_zero])
  have hUb : U * B = 0 := left_cancel (by rw [← mul_assoc, hf, he'])
  have hl := left_strict U hu0
  rw [hf] at hl
  exact hl.not_ge (hm U hu ⟨hu0,hUb⟩)

/-- A shortest nonzero right annihilator is nonzero after reduction. -/
private theorem right_primitive {A B : M} (hb : B ∈ orderLattice) (hn : B ≠ 0)
    (he : A * B = 0) :
    ∃ Y : M, ∃ hy : Y ∈ orderLattice,
      A * Y = 0 ∧ reduce (coeff Y hy 0) ≠ 0 := by
  obtain ⟨Y, hy, ⟨h0, he'⟩, hm⟩ := shortest hb (P := fun T => T ≠ 0 ∧ A * T = 0) ⟨hn, he⟩
  refine ⟨Y, hy, he', ?_⟩
  intro hz
  obtain ⟨U, hu, hf⟩ := (divide hy (divisible hy hz)).2
  have hu0 : U ≠ 0 := fun hu0 => h0 (by rw [← hf, hu0, zero_mul])
  have hAu : A * U = 0 := right_cancel (by rw [mul_assoc, hf, he'])
  have hl := right_strict U hu0
  rw [hf] at hl
  exact hl.not_ge (hm U hu ⟨hu0,hAu⟩)

theorem regular {A B : M} (ha : A ∈ orderLattice) (hb : B ∈ orderLattice)
    (ha0 : A ≠ 0) (hb0 : B ≠ 0) : A * B ≠ 0 := by
  intro hz
  obtain ⟨X, hx, _, hXb, hX⟩ := left_primitive ha ha0 hz
  obtain ⟨Y, hy, hxy, hY⟩ := right_primitive hb hb0 hXb
  apply reduce_mul_ne_zero _ _ hX hY
  rw [← reduce_product hx hy]
  have h0 : coeff (X*Y) (mul_mem hx hy) 0 = 0 := by
    apply Subtype.ext
    change slice 0 (X*Y) = (0 : V)
    rw [hxy, map_zero]
  rw [h0, map_zero]

def cyclicOrder : FullOrder where
  basis := matrixBasis
  one_mem := one_mem
  mul_mem := mul_mem
  regular := regular

end Arithmetic

/-- An actual discrete subgroup with compact quotient and trivial rotation intersection. -/
theorem exists_arithmetic_lattice :
    ∃ Γ : Subgroup (G 7), DiscreteTopology ↥Γ ∧ CompactSpace ((G 7) ⧸ Γ) ∧
      ∀ k ∈ Γ, Rotation k → k = 1 :=
  ⟨Arithmetic.cyclicOrder.group, Arithmetic.cyclicOrder.discrete,
    Arithmetic.cyclicOrder.compact, Arithmetic.cyclicOrder.rotation_eq_one⟩

end KLP
