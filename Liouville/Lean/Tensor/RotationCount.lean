import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Tensor.Contractions

/-! Counting the solutions of one tensor relation by a group of independent rotations. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical
variable {A E V ι : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

theorem vector_card (E : Type) [AddCommGroup E] [Module F E] [FiniteDimensional F E] :
    Nat.card E = 2 ^ finrank F E := by
  let _ : Finite E := Module.finite_of_finite F
  let _ := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  simp [F, ZMod.card]

theorem nonzero_card (E : Type) [AddCommGroup E] [Module F E] [FiniteDimensional F E] :
    Nat.card {x : E // x ≠ 0} = 2 ^ finrank F E - 1 := by
  let _ : Finite E := Module.finite_of_finite F
  let _ := Fintype.ofFinite E
  rw [← vector_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun x : E => x = 0)).trans (by simp)

theorem finset_card (s : Finset ι) : Nat.card s = s.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Change the images prescribed by a relation on a selected basis of indices. -/
def vary [FiniteDimensional F E] (b : Finset ι) (e : ι → E) (G : ι → Aut E)
    (z : b → {x : E // x ≠ 0}) (i : ι) : Aut E :=
  if hi : i ∈ b then transport (G i (e i)) (z ⟨i,hi⟩).val * G i else G i

theorem vary_inside [FiniteDimensional F E] (b : Finset ι) (e : ι → E)
    (G : ι → Aut E) (z : b → {x : E // x ≠ 0}) (i : ι) (hi : i ∈ b) :
    vary b e G z i = transport (G i (e i)) (z ⟨i,hi⟩).val * G i := by
  unfold vary
  split
  · rfl
  · contradiction

theorem vary_outside [FiniteDimensional F E] (b : Finset ι) (e : ι → E)
    (G : ι → Aut E) (z : b → {x : E // x ≠ 0}) (i : ι) (hi : i ∉ b) :
    vary b e G z i = G i := by
  unfold vary
  split
  · contradiction
  · rfl

theorem vary_spec [FiniteDimensional F E] (b : Finset ι) (e : ι → E)
    (G : ι → Aut E) (z : b → {x : E // x ≠ 0}) (i : b) (he : e i ≠ 0) :
    vary b e G z i (e i) = (z i).val := by
  rw [vary_inside b e G z i i.property, mul_apply_eq_comp]
  exact transport_spec ((map_ne_zero_iff _ (G i).injective).mpr he) (z i).property

/-- If the other matrices prescribe one nonzero-vector image at each index in b,
    the number of possible tables falls by a factor of at least (2^d−1)^|b|. -/
theorem count_prescribed [Finite ι] [FiniteDimensional F E]
    (b : Finset ι) (e : ι → E) (hne : ∀ i ∈ b, e i ≠ 0)
    (P : (ι → Aut E) → Prop)
    (hP : ∀ G H, P G → P H → (∀ i ∉ b, G i = H i) →
      ∀ i ∈ b, G i (e i) = H i (e i)) :
    Nat.card {G // P G} * (2 ^ finrank F E - 1) ^ b.card ≤ Nat.card (ι → Aut E) := by
  let _ := finite_aut E
  let pack : {G // P G} × (b → {x : E // x ≠ 0}) → (ι → Aut E) :=
    fun p => vary b e p.1.val p.2
  have hinj : Function.Injective pack := by
    rintro ⟨⟨G,hG⟩,z⟩ ⟨⟨H,hH⟩,y⟩ heq
    change vary b e G z = vary b e H y at heq
    have hout (i : ι) (hi : i ∉ b) : G i = H i := by
      rw [← vary_outside b e G z i hi, heq, vary_outside b e H y i hi]
    have he : z = y := by
      funext i
      apply Subtype.ext
      rw [← vary_spec b e G z i (hne i i.property), heq,
          vary_spec b e H y i (hne i i.property)]
    subst y
    have hgh : G = H := by
      funext i
      by_cases hi : i ∈ b
      · have hh := congrFun heq i
        rw [vary_inside b e G z i hi, vary_inside b e H z i hi, hP G H hG hH hout i hi] at hh
        exact mul_left_cancel hh
      exact hout i hi
    subst H
    rfl
  have hcard := Nat.card_le_card_of_injective pack hinj
  rw [Nat.card_prod, Nat.card_fun (α := ↥b) (β := {x : E // x ≠ 0}),
      nonzero_card, finset_card] at hcard
  exact hcard

def relation (s : Finset ι) (w : ι → V) (u : ι → A ⊗[F] E)
    (G : ι → Aut E) : Prop :=
  ∑ i ∈ s, rotate A (G i) (u i) ⊗ₜ[F] w i = 0

theorem prescribed_tensor [FiniteDimensional F A] [FiniteDimensional F E]
    (s b : Finset ι) (hbs : b ⊆ s) (w : ι → V)
    (hw : LinearIndependent F (fun i : b => w i))
    (u : ι → A ⊗[F] E) (G H : ι → Aut E)
    (hG : relation s w u G) (hH : relation s w u H)
    (hout : ∀ i ∉ b, G i = H i) :
    ∀ i ∈ b, rotate A (G i) (u i) = rotate A (H i) (u i) := by
  let U := fun i => rotate A (G i) (u i) - rotate A (H i) (u i)
  have hs : ∑ i ∈ s, U i ⊗ₜ[F] w i = 0 := by
    simp only [U, TensorProduct.sub_tmul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hG.trans hH.symm)
  have hb : ∑ i : b, U i ⊗ₜ[F] w i = 0 := by
    rw [Finset.sum_coe_sort b (fun i => U i ⊗ₜ[F] w i)]
    refine (Finset.sum_subset hbs ?_).trans hs
    intro i _ hi
    simp [U, hout i hi]
  intro i hi
  exact sub_eq_zero.mp (tensor_sum_independent hw (fun j : b => U j) hb ⟨i,hi⟩)

theorem relation_count [Finite ι] [FiniteDimensional F A] [FiniteDimensional F E]
    [FiniteDimensional F V] (s : Finset ι) (w : ι → V) (u : ι → A ⊗[F] E)
    (hu : ∀ i ∈ s, u i ≠ 0) :
    Nat.card {G // relation s w u G} *
       (2 ^ finrank F E - 1) ^ finrank F ↥(Submodule.span F (w '' (s : Set ι))) ≤
         Nat.card (ι → Aut E) := by
  obtain ⟨b,hbs,hcard,hw⟩ := select_basis w s
  rw [← hcard]
  have hex (i : ι) (hi : i ∈ b) : ∃ f : A →ₗ[F] F, slice E f (u i) ≠ 0 :=
    exists_slice_ne (hu i (hbs hi))
  let f (i : ι) := if hi : i ∈ b then (hex i hi).choose else (0 : A →ₗ[F] F)
  let e := fun i => slice E (f i) (u i)
  have hne (i : ι) (hi : i ∈ b) : e i ≠ 0 := by
    unfold e f
    split
    next h => exact (hex i h).choose_spec
    · contradiction
  apply count_prescribed b e hne
  intro G H hG hH hout i hi
  unfold e
  rw [← slice_rotate, ← slice_rotate, prescribed_tensor s b hbs w hw u G H hG hH hout i hi]

end LiouvilleProblem.Tensor
