import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Tensor.RotationCount
import Tensor.Greedy

/-! A union bound over all possible tensor relations. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical
variable {A E V ι : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

theorem card_union_le {X Y : Type} [Finite X] [Finite Y]
    (Q : Y → Prop) (P : X → Y → Prop) (m n : ℕ)
    (hcover : ∀ y, Q y → ∃ x, P x y)
    (hbound : ∀ x, Nat.card {y // P x y} * m ≤ n) :
    Nat.card {y // Q y} * m ≤ Nat.card X * n := by
  let _ := Fintype.ofFinite X
  let f : {y // Q y} → (Σ x : X, {y // P x y}) :=
    fun y => ⟨(hcover y y.property).choose, y.val, (hcover y y.property).choose_spec⟩
  have hi : Function.Injective f := by
    intro y z he
    exact Subtype.ext (congrArg (fun p : (Σ x : X, {y // P x y}) => p.2.val) he)
  refine le_trans (Nat.mul_le_mul_right m (Nat.card_le_card_of_injective f hi)) ?_
  rw [Nat.card_sigma, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (fun x _ => hbound x)) ?_
  simp [Nat.card_eq_fintype_card]

theorem power_gap (d k D N n r : ℕ)
    (hd : k*D + N + 1 ≤ d) (_hk : 0 < k)
    (hn : 0 < n) (hr : n ≤ k*r) :
    2 ^ (D*n + N) ≤ (2^d - 1) ^ r := by
  have hr' : 1 ≤ r := by
    by_contra! h
    have : r = 0 := by omega
    simp [this] at hr
    omega
  have hbase : 2^(k*D+N) ≤ 2^d - 1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    rw [pow_succ] at h
    have hpos : 0 < 2^(k*D+N) := by positivity
    omega
  refine le_trans ?_ (Nat.pow_le_pow_left hbase r)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have h1 := Nat.mul_le_mul_left D hr
  have h2 := Nat.mul_le_mul_left N hr'
  calc
    _ ≤ D*(k*r)+N*r := Nat.add_le_add h1 (by simpa using h2)
    _ = _ := by ring

abbrev Picks (U : ι → Submodule F (A ⊗[F] E)) (s : Finset ι) :=
  (i : s) → {x : U i // (x : A ⊗[F] E) ≠ 0}

def extendPick (U : ι → Submodule F (A ⊗[F] E)) (s : Finset ι) (x : Picks U s) (i : ι) :
    A ⊗[F] E := if h : i ∈ s then ((x ⟨i,h⟩).val : A ⊗[F] E) else 0

theorem extendPick_mem (U : ι → Submodule F (A ⊗[F] E)) (s : Finset ι) (x : Picks U s)
    (i : ι) (hi : i ∈ s) : extendPick U s x i = ((x ⟨i,hi⟩).val : A ⊗[F] E) := by
  unfold extendPick
  split
  · rfl
  · contradiction

variable [FiniteDimensional F A] [FiniteDimensional F E] [FiniteDimensional F V]

theorem card_picks (U : ι → Submodule F (A ⊗[F] E)) (s : Finset ι) (D : ℕ)
    (hD : ∀ i ∈ s, finrank F (U i) ≤ D) : Nat.card (Picks U s) ≤ 2^(D*s.card) := by
  unfold Picks
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ _i : s, 2^D := by
      refine Finset.prod_le_prod ?_
      intro i _
      let _ : Finite (U i) := Module.finite_of_finite F
      refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
      rw [vector_card]
      exact Nat.pow_le_pow_right (by decide) (hD i i.property)
    _ = _ := by simp [pow_mul]

def active (s : Finset ι) (w : ι → V) (U : ι → Submodule F (A ⊗[F] E))
    (G : ι → Aut E) : Prop :=
  s.Nonempty ∧ ∃ x : Picks U s, relation s w (extendPick U s x) G

def independentSum (s : Finset ι) (w : ι → V) (U : ι → Submodule F (A ⊗[F] E))
    (G : ι → Aut E) : Prop :=
  ∀ u : ι → A ⊗[F] E, (∀ i ∈ s, u i ∈ U i) → relation s w u G → ∀ i ∈ s, u i = 0

omit [FiniteDimensional F A] [FiniteDimensional F E] [FiniteDimensional F V] in
theorem dependent_has_support (s : Finset ι) (w : ι → V)
    (U : ι → Submodule F (A ⊗[F] E)) (G : ι → Aut E)
    (h : ¬independentSum s w U G) : ∃ t : s.powerset, active t w U G := by
  unfold independentSum at h
  push Not at h
  obtain ⟨u, hu, hr, i, hi, hn⟩ := h
  let t := s.filter fun j => u j ≠ 0
  have ht : t ⊆ s := Finset.filter_subset _ _
  let x : Picks U t := fun j =>
    ⟨⟨u j, hu j (ht j.property)⟩, (Finset.mem_filter.mp j.property).2⟩
  refine ⟨⟨t, Finset.mem_powerset.mpr ht⟩, ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩, x, ?_⟩
  change relation t w (extendPick U t x) G
  unfold relation
  calc
    _ = ∑ j ∈ t, rotate A (G j) (u j) ⊗ₜ[F] w j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [extendPick_mem _ _ _ _ hj]
    _ = ∑ j ∈ s, rotate A (G j) (u j) ⊗ₜ[F] w j := by
      apply Finset.sum_subset ht
      intro j hj hj'
      have hz : u j = 0 := by
        by_contra hne
        exact hj' (Finset.mem_filter.mpr ⟨hj,hne⟩)
      simp [hz]
    _ = 0 := hr

variable [Finite ι]

theorem active_count (s : Finset ι) (w : ι → V)
    (U : ι → Submodule F (A ⊗[F] E)) (k D N : ℕ)
    (hD : ∀ i ∈ s, finrank F (U i) ≤ D)
    (hd : k * D + N + 1 ≤ finrank F E) (hk : 0 < k)
    (hdens : s.card ≤ k * finrank F ↥(Submodule.span F (w '' (s : Set ι)))) :
    Nat.card {G // active s w U G} * 2^N ≤ Nat.card (ι → Aut E) := by
  let _ := finite_aut E
  let _ : Finite (A ⊗[F] E) := Module.finite_of_finite F
  by_cases h : s.Nonempty
  · have hbound (x : Picks U s) :
        Nat.card {G // relation s w (extendPick U s x) G} * 2^(D*s.card + N) ≤
          Nat.card (ι → Aut E) := by
      refine le_trans (Nat.mul_le_mul_left _ (power_gap _ _ _ _ _ _ hd hk
        (Finset.card_pos.mpr h) hdens)) ?_
      apply relation_count
      intro i hi
      rw [extendPick_mem U s x i hi]
      exact (x ⟨i,hi⟩).property
    have hc := card_union_le (active s w U)
      (fun x G => relation s w (extendPick U s x) G) _ _ (fun _ hh => hh.2) hbound
    have hcard := (card_picks U s D hD)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(D*s.card))
    rw [pow_add] at hc
    calc
      _ = Nat.card {G // active s w U G} * (2^(D*s.card)*2^N) := by ring
      _ ≤ _ := hc
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  · have hempty : IsEmpty {G // active s w U G} := ⟨fun g => h g.property.1⟩
    simp

/-- Random independent rotations on the last old factor preserve the entire
    sum of the indicated subspaces, with failure probability at most 2^(-l). -/
theorem transverse_count (s : Finset ι) (w : ι → V)
    (U : ι → Submodule F (A ⊗[F] E)) (k D l : ℕ)
    (hD : ∀ i ∈ s, finrank F (U i) ≤ D)
    (hd : k*D + (s.card+l) + 1 ≤ finrank F E) (hk : 0 < k)
    (hdens : ∀ t ⊆ s, t.card ≤ k * finrank F ↥(Submodule.span F (w '' (t : Set ι)))) :
    Nat.card {G // ¬independentSum s w U G} * 2^l ≤ Nat.card (ι → Aut E) := by
  let _ := finite_aut E
  have ht (t : s.powerset) : (t : Finset ι) ⊆ s := Finset.mem_powerset.mp t.property
  have hc := card_union_le (fun G => ¬independentSum s w U G)
    (fun (t : s.powerset) G => active t w U G) _ _
    (dependent_has_support s w U) (fun t => active_count t w U k D (s.card+l)
      (fun i hi => hD i (ht t hi)) hd hk (hdens t (ht t)))
  rw [finset_card, Finset.card_powerset, pow_add] at hc
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^s.card)
  calc
    _ = Nat.card {G // ¬independentSum s w U G} * (2^s.card*2^l) := by ring
    _ ≤ _ := hc

end LiouvilleProblem.Tensor
