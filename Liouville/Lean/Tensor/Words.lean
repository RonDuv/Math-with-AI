import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import RankTest.Averages
import Tensor.Greedy

/-! Expected number of failed assignments along an independent finite trajectory. -/

open scoped BigOperators
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

variable {A V : Type} [AddCommGroup V] [Module F V]
variable {i j k n : ℕ}

theorem ahead_append (g : A → V ≃ₗ[F] V) (v : V) (x : Fin i → A) (y : Fin j → A) :
    ahead (path g v (Fin.append x y)) (i+j+1) i ↔ v ∉ later (trajectory g v y) := by
  let G := firstProduct g x i
  have him : path g v (Fin.append x y) '' Set.Ioo i (i+j+1) =
      G.toLinearMap '' Set.range (fun a : Fin j => trajectory g v y a.succ) := by
    ext z
    constructor
    · rintro ⟨l, ⟨hli, hlj⟩, rfl⟩
      let b : Fin j := ⟨l-i-1, by omega⟩
      refine ⟨trajectory g v y b.succ, ⟨b, rfl⟩, ?_⟩
      change firstProduct g x i (path g v y b.succ.val) = _
      rw [← path_append_right]
      congr 1
      simp [b]
      omega
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨i+b.succ.val, ⟨by simp, by simp⟩, ?_⟩
      exact path_append_right _ _ _ _ _
  have hval : path g v (Fin.append x y) i = G v := by
    rw [path_append_left g v x y i le_rfl]
    rfl
  unfold ahead
  rw [him, ← Submodule.map_span, hval]
  apply not_congr
  constructor
  · rintro ⟨z, hz, hzg⟩
    have he : z = v := G.injective hzg
    exact he ▸ hz
  · intro hv
    exact ⟨v, hv, rfl⟩

def flag (p : Prop) : ℝ := if p then 1 else 0

theorem sum_flag (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ i ∈ s, flag (p i)) = (s.filter p).card := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [flag, h]

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by
  unfold flag
  split <;> norm_num

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases hp : p <;> simp [flag, hp]

theorem avg_flag_nonneg [Fintype A] (ρ : A → ℝ) (hρ : ∀ a, 0 ≤ ρ a)
    (p : (Fin n → A) → Prop) : 0 ≤ avg ρ n (fun x => flag (p x)) :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hρ _) (flag_nonneg _)

theorem at_split [Fintype A] (ρ : A → ℝ) (hn : ∑ a, ρ a = 1)
    (g : A → V ≃ₗ[F] V) (v : V) (k : ℕ) (hi : i ≤ n) :
    avg ρ n (fun x => flag (failed (path g v x) k i ∧ ahead (path g v x) (n+1) i)) =
      avg ρ n (fun x => flag (failed (path g v x) k i)) * pivot ρ g v (n-i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [avg_split, avg_split, Nat.add_sub_cancel_left, ← avg_right]
  unfold avg
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  have hw (y : Fin j → A) :
      failed (path g v (Fin.append x y)) k i ↔ failed (path g v x) k i :=
    failed_prefix _ _ _ _ (path_append_left _ _ _ _)
  simp_rw [hw, ahead_append, flag_and]
  change avg ρ j (fun y => flag (failed (path g v x) k i) * flag (v ∉ later (trajectory g v y))) =
    avg ρ j (fun _ => flag (failed (path g v x) k i)) * pivot ρ g v j
  rw [avg_const ρ hn, avg_left]
  congr 1
  unfold pivot
  congr 1
  funext y
  by_cases h : v ∈ later (trajectory g v y) <;> simp [flag, h]

theorem avg_failed_at_le [Fintype A] (ρ : A → ℝ)
    (hρ : ∀ a, 0 ≤ ρ a) (hn : ∑ a, ρ a = 1)
    (g : A → V ≃ₗ[F] V) (v : V) (k L : ℕ) (hi : i ≤ n) (hl : n ≤ L) :
    avg ρ n (fun x => flag (failed (path g v x) k i)) * pivot ρ g v L ≤
    avg ρ n (fun x => flag (failed (path g v x) k i ∧ ahead (path g v x) (n+1) i)) := by
  rw [at_split ρ hn g v k hi]
  exact mul_le_mul_of_nonneg_left (pivot_anti ρ hρ hn g v (by omega))
    (avg_flag_nonneg ρ hρ _)

def failures (w : ℕ → V) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, flag (failed w k i)

theorem failures_eq (w : ℕ → V) (k n : ℕ) :
    failures w k n = ((Finset.range n).filter (failed w k)).card := by
  simp only [failures, flag, Finset.sum_boole]

/-- Online assignment of the n+1 successive orbit columns fails in expectation
    at most (n+1)/(k p) times when n is within the test horizon. -/
theorem expected_failures (t : Test) (k n : ℕ) (hl : n ≤ t.L) :
    k * (avg t.Q n (fun x => failures (path t.g t.v x) k (n+1)) * t.p) ≤ (n:ℝ)+1 := by
  have hρ : ∀ a, 0 ≤ t.Q a := fun a => (t.posQ a).le
  unfold failures
  rw [avg_sum, Finset.sum_mul]
  calc
    _ ≤ k * ∑ i ∈ Finset.range (n+1), avg t.Q n (fun x =>
          flag (failed (path t.g t.v x) k i ∧ ahead (path t.g t.v x) (n+1) i)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
      intro i hi
      exact avg_failed_at_le _ hρ t.normQ _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hl
    _ ≤ (n:ℝ)+1 := by
      rw [← avg_sum, ← avg_left, ← avg_const t.Q t.normQ n ((n:ℝ)+1)]
      apply avg_le _ hρ
      intro x
      rw [sum_flag _ (fun i => failed (path t.g t.v x) k i ∧ ahead (path t.g t.v x) (n+1) i)]
      exact_mod_cast failed_ahead_bound (path t.g t.v x) k (n+1)

end LiouvilleProblem.Tensor
