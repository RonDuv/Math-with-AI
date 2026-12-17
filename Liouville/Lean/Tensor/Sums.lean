import Mathlib.LinearAlgebra.Dimension.Constructions
import Tensor.Table

/-! Upper and lower rank estimates for the columns retained from each interval. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical
variable {X A E V ι : Type} [AddCommGroup A] [Module F A] [AddCommGroup E] [Module F E]
    [AddCommGroup V] [Module F V] [AddCommGroup X] [Module F X]

theorem sum_finrank_le [FiniteDimensional F X] [FiniteDimensional F V]
    (s : Finset ι) (U : ι → Submodule F X) (Y : Submodule F V)
    (f : ι → X →ₗ[F] V) (hy : ∀ i ∈ s, ∀ x ∈ U i, f i x ∈ Y)
    (hi : ∀ u : ι → X, (∀ i ∈ s, u i ∈ U i) →
      (∑ i ∈ s, f i (u i)) = 0 → ∀ i ∈ s, u i = 0) :
    (∑ i ∈ s, finrank F (U i)) ≤ finrank F Y := by
  let _ : Finite X := Module.finite_of_finite F
  let _ : Finite V := Module.finite_of_finite F
  let B := (i : s) → U i
  let extend (u : B) (i : ι) : X := if h : i ∈ s then (u ⟨i,h⟩).val else 0
  have he (u : B) (i : ι) (h : i ∈ s) : extend u i = (u ⟨i,h⟩).val := by
    unfold extend
    split
    · rfl
    · contradiction
  have hm (u : B) (i : ι) (h : i ∈ s) : extend u i ∈ U i := by
    rw [he u i h]
    exact (u ⟨i,h⟩).property
  let g : B → Y := fun u => ⟨∑ i ∈ s, f i (extend u i),
    Submodule.sum_mem Y (fun i hi' => hy i hi' _ (hm u i hi'))⟩
  have hgi : Function.Injective g := by
    intro u v huv
    have hne : ∑ i ∈ s, f i (extend u i - extend v i) = 0 := by
      simp only [map_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrArg Subtype.val huv)
    have hn := hi _ (fun i hi' => (U i).sub_mem (hm u i hi') (hm v i hi')) hne
    funext i
    apply Subtype.ext
    rw [← he u i i.property, ← he v i i.property]
    exact sub_eq_zero.mp (hn i i.property)
  have hc := Nat.card_le_card_of_injective g hgi
  change Nat.card ((i : s) → U i) ≤ Nat.card Y at hc
  rw [Nat.card_pi, vector_card] at hc
  simp_rw [vector_card] at hc
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort s (fun i => finrank F (U i))] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

def addColumn (X : Type) [AddCommGroup X] [Module F X] (w : V) :
    X →ₗ[F] X ⊗[F] V := (TensorProduct.mk F X V).flip w

@[simp] theorem addColumn_apply (x : X) (w : V) : addColumn X w x = x ⊗ₜ[F] w := rfl

theorem padded_rank [FiniteDimensional F X] [FiniteDimensional F V]
    (s : Finset ι) (w : ι → V) (U : ι → Submodule F X) (Y : Submodule F (X ⊗[F] V))
    (hy : ∀ i ∈ s, ∀ x ∈ U i, x ⊗ₜ[F] w i ∈ Y)
    (h : LinearIndependent F (fun i : s => w i)) :
    (∑ i ∈ s, finrank F (U i)) ≤ finrank F Y := by
  apply sum_finrank_le s U Y (fun i => addColumn X (w i)) hy
  intro u _ hu i hi
  have he : ∑ j : s, u j ⊗ₜ[F] w j = 0 := by
    rw [Finset.sum_coe_sort s (fun j => u j ⊗ₜ[F] w j)]
    exact hu
  exact tensor_sum_independent h (fun j : s => u j) he ⟨i,hi⟩

theorem rotated_rank [FiniteDimensional F A] [FiniteDimensional F E] [FiniteDimensional F V]
    (s : Finset ι) (w : ι → V) (U : ι → Submodule F (A ⊗[F] E))
    (G : ι → Aut E) (Y : Submodule F ((A ⊗[F] E) ⊗[F] V))
    (hy : ∀ i ∈ s, ∀ x ∈ U i, rotate A (G i) x ⊗ₜ[F] w i ∈ Y)
    (h : independentSum s w U G) :
    (∑ i ∈ s, finrank F (U i)) ≤ finrank F Y :=
  sum_finrank_le s U Y (fun i => (addColumn _ (w i)).comp (rotate A (G i)).toLinearMap) hy h

theorem rank_upper [FiniteDimensional F X] [FiniteDimensional F V]
    (W : Submodule F V) (S : Set (X ⊗[F] V))
    (h : ∀ z ∈ S, ∃ x : X, ∃ w ∈ W, x ⊗ₜ[F] w = z) :
    finrank F ↥(Submodule.span F S) ≤ finrank F X * finrank F W := by
  let g := TensorProduct.map (LinearMap.id : X →ₗ[F] X) W.subtype
  have hs : Submodule.span F S ≤ LinearMap.range g := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨x,w,hw,rfl⟩ := h z hz
    exact ⟨x ⊗ₜ[F] (⟨w,hw⟩ : W), by simp [g]⟩
  refine (Submodule.finrank_mono hs).trans ((LinearMap.finrank_range_le g).trans ?_)
  exact (Module.finrank_tensorProduct (R := F) (S := F) (M := X) (M' := ↥W)).le

end LiouvilleProblem.Tensor
