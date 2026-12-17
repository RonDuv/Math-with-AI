import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring
import RankTest.Basic

/-! Tensor coordinates, linear independence and changes of basis over the binary field. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

variable {A E V ι : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

abbrev Aut (W : Type) [AddCommGroup W] [Module F W] := W ≃ₗ[F] W

theorem finite_aut (W : Type) [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] : Finite (Aut W) := by
  let _ : Finite W := Module.finite_of_finite F
  apply Finite.of_injective (fun g : Aut W => (g : W → W))
  intro g h hgh
  ext x
  exact congrFun hgh x

theorem exists_transport [FiniteDimensional F E] {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : Aut E, g x = y := by
  have hsingle (z : E) (hz : z ≠ 0) : Function.Injective (LinearMap.toSpanSingleton F E z) := by
    intro a b he
    simp only [LinearMap.toSpanSingleton_apply] at he
    exact smul_left_injective F hz he
  let a := LinearEquiv.ofInjective _ (hsingle x hx)
  let b := LinearEquiv.ofInjective _ (hsingle y hy)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  refine ⟨g, ?_⟩
  have he : (b 1 : E) = g (a 1) := by simpa using hg (a 1)
  change LinearMap.toSpanSingleton F E y 1 = g (LinearMap.toSpanSingleton F E x 1) at he
  simpa using he.symm

/-- A chosen change of basis carrying one nonzero vector to another. -/
def transport [FiniteDimensional F E] (x y : E) : Aut E :=
  if h : x ≠ 0 ∧ y ≠ 0 then (exists_transport h.1 h.2).choose else 1

theorem transport_spec [FiniteDimensional F E] {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    transport x y x = y := by
  unfold transport
  split
  next h => exact (exists_transport h.1 h.2).choose_spec
  · tauto

def rotate (A : Type) [AddCommGroup A] [Module F A] (g : Aut E) : Aut (A ⊗[F] E) :=
  TensorProduct.congr (LinearEquiv.refl F A) g

@[simp] theorem rotate_tmul (g : Aut E) (a : A) (x : E) :
    rotate A g (a ⊗ₜ[F] x) = a ⊗ₜ[F] g x := by simp [rotate]

theorem rotate_mul (g h : Aut E) (x : A ⊗[F] E) :
    rotate A (g * h) x = rotate A g (rotate A h x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a e => simp
  | add x y ih jh => simp [ih,jh]

def slice (E : Type) [AddCommGroup E] [Module F E] (f : A →ₗ[F] F) :
    A ⊗[F] E →ₗ[F] E :=
  (TensorProduct.lid F E).toLinearMap.comp (TensorProduct.map f LinearMap.id)

@[simp] theorem slice_tmul (f : A →ₗ[F] F) (a : A) (e : E) :
    slice E f (a ⊗ₜ[F] e) = f a • e := by simp [slice]

theorem slice_rotate (f : A →ₗ[F] F) (g : Aut E) (x : A ⊗[F] E) :
    slice E f (rotate A g x) = g (slice E f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a e => simp
  | add x y ih jh => simp [ih, jh]

theorem tensor_expansion [Fintype ι] (b : Basis ι F A) (x : A ⊗[F] E) :
    ∑ i, b i ⊗ₜ[F] slice E (b.coord i) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a e =>
    simp only [slice_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    change (∑ i, b.repr a i • b i) ⊗ₜ[F] e = _
    rw [b.sum_repr]
  | add x y ih jh =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ih, jh]

theorem exists_slice_ne [FiniteDimensional F A] {x : A ⊗[F] E} (hx : x ≠ 0) :
    ∃ f : A →ₗ[F] F, slice E f x ≠ 0 := by
  by_contra! hf
  exact hx (by simpa [hf] using (tensor_expansion (finBasis F A) x).symm)

theorem exists_functional_ne [FiniteDimensional F A] {x : A} (hx : x ≠ 0) :
    ∃ f : A →ₗ[F] F, f x ≠ 0 := by
  by_contra! hf
  let b := finBasis F A
  have hb (i : Fin (finrank F A)) : b.repr x i = 0 := hf (b.coord i)
  exact hx (by simpa [hb] using (b.sum_repr x).symm)

theorem tensor_sum_independent [Fintype ι] [FiniteDimensional F A]
    {w : ι → V} (hw : LinearIndependent F w)
    (u : ι → A) (hu : ∑ i, u i ⊗ₜ[F] w i = 0) : ∀ i, u i = 0 := by
  intro i
  by_contra h
  obtain ⟨f, hf⟩ := exists_functional_ne h
  apply hf
  apply Fintype.linearIndependent_iff.mp hw (fun j => f (u j)) _ i
  simpa using congrArg (slice V f) hu

theorem select_basis [FiniteDimensional F V] (w : ι → V) (s : Finset ι) :
    ∃ b : Finset ι, b ⊆ s ∧ b.card = finrank F ↥(Submodule.span F (w '' (s : Set ι))) ∧
      LinearIndependent F (fun i : b => w i) := by
  obtain ⟨b, hbs, _, hspan, hb⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F w) (Set.empty_subset (s : Set ι))
  have hfin := (Finset.finite_toSet s).subset hbs
  have he : Submodule.span F (w '' (s : Set ι)) = Submodule.span F (w '' b) :=
    le_antisymm (Submodule.span_le.mpr hspan) (Submodule.span_mono (Set.image_mono hbs))
  have hco : (hfin.toFinset : Set ι) = b := hfin.coe_toFinset
  have hh : LinearIndependent F (fun i : hfin.toFinset => w i) := by
    apply LinearIndepOn.linearIndependent
    rwa [hco]
  refine ⟨hfin.toFinset, ?_, ?_, hh⟩
  · intro i hi
    exact hbs (hfin.mem_toFinset.mp hi)
  · have hc := linearIndependent_iff_card_eq_finrank_span.mp hh
    have him : Set.range (fun i : hfin.toFinset => w i) = w '' b := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, hfin.mem_toFinset.mp i.property, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hfin.mem_toFinset.mpr hi⟩, rfl⟩
    rw [he]
    rw [him, Fintype.card_coe] at hc
    exact hc

end LiouvilleProblem.Tensor
