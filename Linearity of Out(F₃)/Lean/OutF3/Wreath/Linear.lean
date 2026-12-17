import OutF3.Wreath.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.EquivFin

/-! A faithful block monomial representation. -/

set_option autoImplicit false
noncomputable section
namespace OutF3.Wreath

section Blocks
variable {I G : Type} [Group G] [Fintype I] [DecidableEq I] {d : ℕ}
variable (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)

private def block (x : Wreath I G) : Matrix (I × Fin d) (I × Fin d) ℂ :=
  Matrix.of fun i j => if x.p j.1 = i.1 then (ρ (x.f j.1)).val i.2 j.2 else 0

omit [Fintype I] in
private theorem block_one : block ρ (1 : Wreath I G) = 1 := by
  apply Matrix.ext
  rintro ⟨i, r⟩ ⟨j, s⟩
  by_cases h : i = j
  · subst j
    simp [block, Matrix.one_apply]
  · simp [block, Matrix.one_apply, h, Ne.symm h]

private theorem block_mul (x y : Wreath I G) :
    block ρ (x * y) = block ρ x * block ρ y := by
  apply Matrix.ext
  rintro ⟨i, r⟩ ⟨j, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (y.p j)]
  · by_cases h : x.p (y.p j) = i <;>
      simp [block, Equiv.Perm.mul_apply, h, Matrix.mul_apply]
  · intro k _ hk
    simp [block, Ne.symm hk]
  · simp

private def blocks : Wreath I G →* Matrix (I × Fin d) (I × Fin d) ℂ where
  toFun := block ρ
  map_one' := block_one ρ
  map_mul' := block_mul ρ

private theorem blocks_injective [NeZero d] (hρ : Function.Injective ρ) :
    Function.Injective (blocks (I := I) ρ) := by
  intro x y h
  have ent (i : I) (r s : Fin d) :=
    congrArg (fun A : Matrix (I × Fin d) (I × Fin d) ℂ => A (x.p i, r) (i, s)) h
  have hp (i : I) : x.p i = y.p i := by
    by_contra he
    apply (ρ (x.f i)).ne_zero
    apply Matrix.ext
    intro r s
    simpa [blocks, block, Ne.symm he] using ent i r s
  refine Wreath.ext (Equiv.Perm.ext hp) ?_
  funext i
  apply hρ
  apply Units.ext
  apply Matrix.ext
  intro r s
  simpa [blocks, block, hp] using ent i r s

end Blocks

/-- The precise dimension of the block representation. -/
theorem linear_fixed (I : Type) [Fintype I] {G : Type} [Group G] {d : ℕ} (hd : 0 < d)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (hρ : Function.Injective ρ) :
    ∃ τ : Wreath I G →* Matrix.GeneralLinearGroup (Fin (Fintype.card I * d)) ℂ,
      Function.Injective τ := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let f := Matrix.reindexRingEquiv ℂ (Fintype.equivFin (I × Fin d))
  let g := f.toMonoidHom.comp (blocks (I := I) ρ)
  have hsize : Fintype.card I * d = Fintype.card (I × Fin d) := by simp
  rw [hsize]
  refine ⟨g.toHomUnits, ?_⟩
  intro x y hxy
  apply blocks_injective ρ hρ
  exact f.injective (congrArg Units.val hxy)

/-- A finite nonempty permutation index preserves finite-dimensional linearity. -/
theorem linear (I : Type) [Fintype I] [Nonempty I] {G : Type} [Group G]
    (h : ∃ d : ℕ, 0 < d ∧ ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ,
      Function.Injective ρ) :
    ∃ d : ℕ, 0 < d ∧ ∃ ρ : Wreath I G →* Matrix.GeneralLinearGroup (Fin d) ℂ,
      Function.Injective ρ := by
  obtain ⟨d, hd, ρ, hρ⟩ := h
  exact ⟨Fintype.card I * d, Nat.mul_pos Fintype.card_pos hd, linear_fixed I hd ρ hρ⟩

end OutF3.Wreath
