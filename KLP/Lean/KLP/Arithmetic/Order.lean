import Problem
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Matrix.Vec

/-! Full integral orders without zero divisors in the real matrix algebra of degree seven. -/
noncomputable section
namespace KLP.Arithmetic
open Matrix Module
open scoped Matrix.Norms.Elementwise Kronecker

abbrev M := Matrix (Fin 7) (Fin 7) ℝ
abbrev J := Fin 7 × Fin 7
abbrev ZM := Matrix J J ℤ

/-- The integral span of a real basis. -/
def integral (B : Basis J ℝ M) := Submodule.span ℤ (Set.range B)

structure FullOrder where
  basis : Basis J ℝ M
  one_mem : (1 : M) ∈ integral basis
  mul_mem : ∀ {A B : M}, A ∈ integral basis → B ∈ integral basis → A * B ∈ integral basis
  regular : ∀ {A B : M}, A ∈ integral basis → B ∈ integral basis → A ≠ 0 → B ≠ 0 → A * B ≠ 0

private def vecEquiv : M ≃ₗ[ℝ] (J → ℝ) where
  toFun := Matrix.vec
  invFun v := Matrix.of fun i j => v (j, i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Column vectorization sends the left regular action to seven copies of the matrix. -/
theorem det_lmul (A : M) : LinearMap.det (LinearMap.mulLeft ℝ A) = A.det ^ 7 := by
  let B := Basis.ofEquivFun vecEquiv
  have hv (X : M) : (B.repr X : J → ℝ) = X.vec := by
    ext i
    exact Basis.ofEquivFun_repr_apply vecEquiv X i
  have he : Algebra.leftMulMatrix B A = (1 : M) ⊗ₖ A := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨X, rfl⟩ := (Matrix.vec_bijective (R := ℝ) (m := Fin 7) (n := Fin 7)).surjective v
    rw [← vec_mul_eq_mulVec, ← hv, Algebra.leftMulMatrix_mulVec_repr, hv]
  rw [← LinearMap.det_toMatrix B, Algebra.toMatrix_lmul_eq, he, Matrix.det_kronecker]
  simp

theorem det_reg (B : Basis J ℝ M) (A : M) :
    (Algebra.leftMulMatrix B A).det = A.det ^ 7 := by
  rw [← Algebra.toMatrix_lmul_eq, LinearMap.det_toMatrix, det_lmul]

namespace FullOrder
variable (O : FullOrder)

/-- Integer left multiplication in the lattice basis. -/
theorem integral_reg {A : M} (ha : A ∈ integral O.basis) :
    ∃ C : ZM, (Int.castRingHom ℝ).mapMatrix C = Algebra.leftMulMatrix O.basis A := by
  have h (i j : J) : ∃ z : ℤ, (Int.castRingHom ℝ) z = O.basis.repr (A * O.basis j) i :=
    (O.basis.mem_span_iff_repr_mem ℤ _).mp
      (O.mul_mem ha (Submodule.subset_span (Set.mem_range_self j))) i
  choose c hc using h
  refine ⟨Matrix.of c, ?_⟩
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact hc i j

/-- Conversely, integrality of left multiplication implies membership by evaluating at one. -/
theorem mem_of_integral_reg {A : M} {C : ZM}
    (hc : (Int.castRingHom ℝ).mapMatrix C = Algebra.leftMulMatrix O.basis A) :
    A ∈ integral O.basis := by
  have h (i : J) : ∃ z : ℤ, (Int.castRingHom ℝ) z = O.basis.repr 1 i :=
    (O.basis.mem_span_iff_repr_mem ℤ _).mp O.one_mem i
  choose v hv using h
  apply (O.basis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  refine ⟨(C *ᵥ v) i, ?_⟩
  change (Int.castRingHom ℝ) _ = _
  rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, hc,
    show (Int.castRingHom ℝ) ∘ v = (O.basis.repr 1 : J → ℝ) from funext hv,
    Algebra.leftMulMatrix_mulVec_repr, mul_one]

theorem det_ne_zero {A : M} (ha : A ∈ integral O.basis) (hn : A ≠ 0) :
    A.det ≠ 0 := by
  obtain ⟨C, hc⟩ := O.integral_reg ha
  intro h
  have hz : C.det = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero, Int.cast_det]
    change ((Int.castRingHom ℝ).mapMatrix C).det = _
    rw [hc, det_reg, h, zero_pow (by decide : 7 ≠ 0)]
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let w := (Int.castRingHom ℝ) ∘ v
  let X := O.basis.equivFun.symm w
  have hx : (O.basis.repr X : J → ℝ) = w := O.basis.equivFun.apply_symm_apply w
  have hxm : X ∈ integral O.basis := by
    apply (O.basis.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    exact ⟨v i, (congrFun hx i).symm⟩
  have hxn : X ≠ 0 := by
    intro h0
    apply hv
    funext i
    have ht : (v i : ℝ) = O.basis.repr X i := (congrFun hx i).symm
    rw [h0, map_zero, Finsupp.zero_apply] at ht
    exact Int.cast_eq_zero.mp ht
  apply O.regular ha hxm hn hxn
  apply O.basis.equivFun.injective
  rw [map_zero, Basis.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr, hx, ← hc]
  funext i
  change (C.map (Int.castRingHom ℝ) *ᵥ (Int.castRingHom ℝ) ∘ v) i = 0
  rw [← RingHom.map_mulVec, he, Pi.zero_apply, map_zero]

def group : Subgroup (G 7) where
  carrier := {g | (g : M) ∈ integral O.basis ∧ ((g⁻¹ : G 7) : M) ∈ integral O.basis}
  one_mem' := by simpa using And.intro O.one_mem O.one_mem
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    exact ⟨O.mul_mem hg hh, by rw [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul]; exact O.mul_mem hh' hg'⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    exact ⟨hg', by rw [inv_inv]; exact hg⟩

private theorem discrete_basis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Basis J ℝ E) : DiscreteTopology ↥(Submodule.span ℤ (Set.range B)) :=
  inferInstance

theorem discrete : DiscreteTopology ↥O.group := by
  have : DiscreteTopology ↥(integral O.basis) := discrete_basis O.basis
  let f : ↥O.group → ↥(integral O.basis) := fun g => ⟨g.val.val, g.property.1⟩
  have hf : Continuous f := by
    have hc : Continuous (fun g : ↥O.group => (g.val : M)) :=
      SpecialLinearGroup.isClosedEmbedding_val.continuous.comp continuous_subtype_val
    exact hc.subtype_mk _
  apply DiscreteTopology.of_continuous_injective hf
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun a : ↥(integral O.basis) => a.val) h

/-- In odd dimension every rotation has eigenvalue one. -/
theorem rotation_eq_one (g : G 7) (hg : g ∈ O.group) (hr : Rotation g) : g = 1 := by
  have ht : (g : M)ᵀ * g.val = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hr i j
  have hdet : ((g : M) - 1).det = 0 := by
    have h' : (g : M)ᵀ * (g.val - 1) = -(g.val - 1)ᵀ := by
      rw [Matrix.mul_sub, ht, Matrix.mul_one, transpose_sub, transpose_one, neg_sub]
    have hh := congrArg Matrix.det h'
    rw [det_mul, det_transpose, g.property, one_mul, det_neg, det_transpose, Fintype.card_fin] at hh
    norm_num at hh
    linarith
  have hmem := (integral O.basis).sub_mem hg.1 O.one_mem
  have h : g.val - 1 = 0 := by_contra fun hn => O.det_ne_zero hmem hn hdet
  exact Subtype.ext (sub_eq_zero.mp h)

end FullOrder
end KLP.Arithmetic
