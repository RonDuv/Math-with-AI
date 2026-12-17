import Mathlib.Algebra.BigOperators.Group.List.Basic
import Tensor.Transverse
import Tensor.Words

/-! From independent changes of basis to products read from a finite random table. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical
variable {A E V ι J G : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V] {n : ℕ}

theorem table_count [Group G] [Finite G] [Finite J]
    (idx : Fin n → J) (hidx : Function.Injective idx)
    (R : (J → G) → Fin (n+1) → G)
    (hzero : ∀ T, R T 0 = 1)
    (hrec : ∀ T S, R T = R S → ∀ i, T (idx i) = S (idx i))
    (P : (Fin (n+1) → G) → Prop)
    (hP : ∀ f a, P f → P (fun i => a * f i))
    (m : ℕ) (hc : Nat.card {f // P f} * m ≤ Nat.card (Fin (n+1) → G)) :
    Nat.card {T // P (R T)} * m ≤ Nat.card (J → G) := by
  let X := {T // P (R T)} × (Fin (n+1) → G)
  let Y := (J → G) × {f // P f}
  let pack : X → Y := fun p =>
    (Function.extend idx (fun i => p.2 i.succ) p.1.val,
      ⟨fun i => p.2 0 * R p.1.val i, hP _ _ p.1.property⟩)
  have hi : Function.Injective pack := by
    rintro ⟨⟨T,hT⟩, a⟩ ⟨⟨S,hS⟩, b⟩ he
    have he₁ : Function.extend idx (fun i => a i.succ) T =
        Function.extend idx (fun i => b i.succ) S := congrArg Prod.fst he
    have he₂ : (fun i => a 0 * R T i) = (fun i => b 0 * R S i) :=
      congrArg (fun p : Y => p.2.val) he
    have hab0 : a 0 = b 0 := by simpa [hzero] using congrFun he₂ 0
    have hab : a = b := by
      funext i
      refine Fin.cases hab0 ?_ i
      intro j
      simpa only [hidx.extend_apply] using congrFun he₁ (idx j)
    subst b
    have hr : R T = R S := funext fun i => mul_left_cancel (congrFun he₂ i)
    have hts : T = S := by
      funext j
      by_cases h : ∃ i, idx i = j
      · obtain ⟨i,rfl⟩ := h
        exact hrec _ _ hr i
      · simpa only [Function.extend_apply' _ _ _ h] using congrFun he₁ j
    subst S
    rfl
  have hcard := Nat.card_le_card_of_injective pack hi
  change Nat.card ({T // P (R T)} × (Fin (n+1) → G)) ≤
    Nat.card ((J → G) × {f // P f}) at hcard
  rw [Nat.card_prod, Nat.card_prod] at hcard
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := Fin (n+1) → G))
  calc
    _ = (Nat.card {T // P (R T)} * Nat.card (Fin (n+1) → G)) * m := by ring
    _ ≤ _ := Nat.mul_le_mul_right m hcard
    _ = Nat.card (J → G) * (Nat.card {f // P f} * m) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hc

def products [Group G] (w : Fin n → G) (i : Fin (n+1)) : G :=
  ((List.ofFn w).take i.val).prod

@[simp] theorem products_zero [Group G] (w : Fin n → G) : products w 0 = 1 := by
  simp [products]

theorem products_succ [Group G] (w : Fin n → G) (i : Fin n) :
    products w i.succ = products w i.castSucc * w i := by
  unfold products
  rw [Fin.val_succ, List.prod_take_succ _ _ (by simp)]
  simp

theorem recover_entries [Group G] (idx : Fin n → J) (letter : Fin n → G → G)
    (h : ∀ i, Function.Injective (letter i)) (T S : J → G)
    (he : products (fun i => letter i (T (idx i))) = products (fun i => letter i (S (idx i)))) :
    ∀ i, T (idx i) = S (idx i) := by
  intro i
  have hs := congrFun he i.succ
  rw [products_succ, products_succ, he] at hs
  exact h i (mul_left_cancel hs)

theorem relation_left (s : Finset ι) (w : ι → V) (u : ι → A ⊗[F] E)
    (f : ι → Aut E) (a : Aut E) (h : relation s w u f) :
    relation s w u (fun i => a * f i) := by
  have hh := congrArg (fun z => TensorProduct.congr (rotate A a) (LinearEquiv.refl F V) z) h
  unfold relation
  simpa only [map_sum, TensorProduct.congr_tmul, LinearEquiv.refl_apply, map_zero, rotate_mul] using hh

theorem dependent_left (s : Finset ι) (w : ι → V) (U : ι → Submodule F (A ⊗[F] E))
    (f : ι → Aut E) (a : Aut E) (h : ¬independentSum s w U f) :
    ¬independentSum s w U (fun i => a * f i) := by
  intro hind
  apply h
  intro u hu hr
  exact hind u hu (relation_left _ _ _ _ _ hr)

theorem retained_density_fin [FiniteDimensional F V] (w : ℕ → V) (k : ℕ)
    (t : Finset (Fin (n+1))) (h : ∀ i ∈ t, ¬failed w k i.val) :
    t.card ≤ k * finrank F ↥(Submodule.span F
      ((fun i : Fin (n+1) => w i.val) '' (t : Set (Fin (n+1))))) := by
  have hsub : t.image Fin.val ⊆ retained w k (n+1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, h i hi⟩
  have hd := retained_density w k _ _ hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.coe_image,
      Set.image_image] at hd
  exact hd

/-- For any fixed history using fresh table indices, the probability of linear
    dependence under a uniform table obeys the same bound as for fresh matrices. -/
theorem transverse_table [FiniteDimensional F A] [FiniteDimensional F E]
    [FiniteDimensional F V] [Finite J]
    (idx : Fin n → J) (hidx : Function.Injective idx)
    (letter : Fin n → Aut E → Aut E) (hinj : ∀ i, Function.Injective (letter i))
    (s : Finset (Fin (n+1))) (w : ℕ → V)
    (U : Fin (n+1) → Submodule F (A ⊗[F] E)) (k D l : ℕ)
    (hD : ∀ i ∈ s, finrank F (U i) ≤ D)
    (hd : k*D + (n+1+l) + 1 ≤ finrank F E) (hk : 0 < k)
    (hkeep : ∀ i ∈ s, ¬failed w k i.val) :
    Nat.card {T : J → Aut E // ¬independentSum s (fun i => w i.val) U
      (products (fun i => letter i (T (idx i))))} * 2^l ≤ Nat.card (J → Aut E) := by
  let _ := finite_aut E
  refine table_count idx hidx (fun T => products fun i => letter i (T (idx i)))
      (fun _ => products_zero _) (recover_entries idx letter hinj)
      (fun f => ¬independentSum s (fun i => w i.val) U f)
      (dependent_left _ _ _) _ ?_
  apply transverse_count s _ U k D l hD _ hk
  · intro t ht
    exact retained_density_fin w k t fun i hi => hkeep i (ht hi)
  · have hsc : s.card ≤ n+1 := by simpa using Finset.card_le_univ s
    omega

end LiouvilleProblem.Tensor
