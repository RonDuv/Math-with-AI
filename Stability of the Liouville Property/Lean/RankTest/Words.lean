import RankTest.Averages

/-! Rank increments and the extraction of a finite rank test from a long trajectory. -/
open scoped BigOperators
open Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.RankTest
open Classical
variable {A V : Type} [AddCommGroup V] [Module F V] {n : ℕ}

theorem avg_cons [Fintype A] (ρ : A → ℝ) (f : (Fin (n+1) → A) → ℝ) :
    avg ρ (n+1) f =
      ∑ a, ρ a * avg ρ n (fun x => f (Fin.cons a x)) := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fin.prod_univ_succ]
  simp [Fin.consEquiv, mul_assoc]

theorem avg_add [Fintype A] (ρ : A → ℝ) (f g : (Fin n → A) → ℝ) :
    avg ρ n (fun x => f x + g x) = avg ρ n f + avg ρ n g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem head_trajectory (g : A → V ≃ₗ[F] V) (v : V) (x : Fin n → A) (a : A)
    (i : Fin (n+1)) :
    trajectory g v (Fin.cons a x) i.succ = g a (trajectory g v x i) := by
  unfold trajectory firstProduct
  rw [List.ofFn_succ]
  simp [Function.comp_def]

@[simp] theorem zero_trajectory (g : A → V ≃ₗ[F] V) (v : V) (x : Fin n → A) :
    trajectory g v x 0 = v := by
  simp [trajectory, firstProduct]

theorem later_cons (g : A → V ≃ₗ[F] V) (v : V) (x : Fin n → A) (a : A) :
    later (trajectory g v (Fin.cons a x)) =
      (columns (trajectory g v x)).map (g a).toLinearMap := by
  unfold later columns
  rw [Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, head_trajectory, LinearEquiv.coe_coe]

theorem columns_eq (w : Fin (n + 1) → V) :
    columns w = later w ⊔ Submodule.span F {w 0} := by
  have hw : Set.range w = insert (w 0) (Set.range fun i : Fin n => w i.succ) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
    · rintro (rfl|⟨j, rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨j.succ,rfl⟩
  rw [columns, hw, Submodule.span_insert, sup_comm]
  rfl

variable [Module.Finite F V]

theorem finrank_inc (w : Fin (n+1) → V) :
    (finrank F (columns w) : ℝ) = finrank F (later w) +
      if w 0 ∈ later w then (0 : ℝ) else 1 := by
  rw [columns_eq]
  split
  next h =>
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h), add_zero]
  next h =>
    have hz : w 0 ≠ 0 := fun he => h (he ▸ (later w).zero_mem)
    have hd : Disjoint (later w) (Submodule.span F {w 0}) :=
      Submodule.disjoint_span_singleton.mpr (fun hm => (h hm).elim)
    have he := Submodule.finrank_sup_add_finrank_inf_eq (later w) (Submodule.span F {w 0})
    rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton hz] at he
    exact_mod_cast he

variable [Fintype A] (ρ : A → ℝ) (g : A → V ≃ₗ[F] V) (v : V)

omit [Module.Finite F V] in
theorem avg_later (hn : ∑ a, ρ a = 1) (n : ℕ) :
    avg ρ (n+1) (fun x => (finrank F (later (trajectory g v x)) : ℝ)) = rank ρ g v n := by
  rw [avg_cons]
  have he (a : A) (x : Fin n → A) : finrank F (later (trajectory g v (Fin.cons a x))) =
      finrank F (columns (trajectory g v x)) := by
    rw [later_cons]
    exact LinearEquiv.finrank_map_eq (g a) _
  simp only [he]
  rw [← Finset.sum_mul, hn, one_mul]
  rfl

theorem rank_succ (hn : ∑ a, ρ a = 1) (n : ℕ) :
    rank ρ g v (n+1) = rank ρ g v n + pivot ρ g v (n+1) := by
  rw [rank, pivot]
  simp_rw [finrank_inc, zero_trajectory]
  rw [avg_add, avg_later ρ g v hn]

omit [Module.Finite F V] in
theorem pivot_bounds (hp : ∀ a, 0 ≤ ρ a) (hn : ∑ a, ρ a = 1) (n : ℕ) :
    0 ≤ pivot ρ g v n ∧ pivot ρ g v n ≤ 1 := by
  unfold pivot
  constructor
  · conv_lhs => rw [← avg_const ρ hn n 0]
    apply avg_le ρ hp
    intro x
    split <;> norm_num
  · conv_rhs => rw [← avg_const ρ hn n 1]
    apply avg_le ρ hp
    intro x
    split <;> norm_num

theorem rank_mono (hp : ∀ a, 0 ≤ ρ a) (hn : ∑ a, ρ a = 1) :
    Monotone (rank ρ g v) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [rank_succ ρ g v hn]
  exact le_add_of_nonneg_right (pivot_bounds ρ g v hp hn _).1

theorem rank_upper (hp : ∀ a, 0 ≤ ρ a) (hn : ∑ a, ρ a = 1) (n : ℕ) :
    rank ρ g v n ≤ n + 1 := by
  induction n with
  | zero =>
    rw [rank, Nat.cast_zero, zero_add, ← avg_const ρ hn 0 1]
    apply avg_le ρ hp
    intro x
    have h : later (trajectory g v x) = ⊥ := by
      unfold later
      have he : Set.range (fun i : Fin 0 => trajectory g v x i.succ) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
      rw [he, Submodule.span_empty]
    rw [finrank_inc, h, finrank_bot, Nat.cast_zero, zero_add]
    split <;> norm_num
  | succ n ih =>
    rw [rank_succ ρ g v hn, Nat.cast_add, Nat.cast_one]
    exact add_le_add ih (pivot_bounds ρ g v hp hn _).2

theorem slope (hp : ∀ a, 0 ≤ ρ a) (hn : ∑ a, ρ a = 1) {L S : ℕ} (h : L ≤ S) :
    rank ρ g v S ≤ (L : ℝ) + 1 + S * pivot ρ g v L := by
  induction S, h using Nat.le_induction with
  | base =>
    exact (rank_upper ρ g v hp hn L).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (pivot_bounds ρ g v hp hn _).1))
  | succ S h ih =>
    rw [rank_succ ρ g v hn, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact add_le_add ih (pivot_anti ρ hp hn g v (Nat.le_succ_of_le h))

end LiouvilleProblem.RankTest
