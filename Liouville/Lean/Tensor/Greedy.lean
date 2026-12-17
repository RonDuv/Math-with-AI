import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Sort
import RankTest.Basic

/-! Online selection of trajectory columns using a fixed number of subspaces. -/

open scoped BigOperators
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

variable {V : Type} [AddCommGroup V] [Module F V]

abbrev Bins (k : ℕ) (W : Type) [AddCommGroup W] [Module F W] :=
  Fin k → Submodule F W

variable {k : ℕ}

/-- Extend a subspace not containing the given vector, if there is one. -/
def put (B : Bins k V) (x : V) : Bins k V :=
  if h : ∃ j, x ∉ B j then
    fun i => if i = h.choose then B i ⊔ Submodule.span F {x} else B i
  else B

theorem put_of_exists (B : Bins k V) (x : V) (h : ∃ j, x ∉ B j) :
    put B x = fun i => if i = h.choose then B i ⊔ Submodule.span F {x} else B i := by
  unfold put
  split
  · rfl
  · contradiction

theorem put_of_not_exists (B : Bins k V) (x : V) (h : ¬ ∃ j, x ∉ B j) :
    put B x = B := by
  unfold put
  split
  · contradiction
  · rfl

theorem le_put (B : Bins k V) (x : V) : B ≤ put B x := by
  intro i
  unfold put
  split
  · simp only
    split
    · exact le_sup_left
    · exact le_rfl
  · exact le_rfl

/-- State before reading the column numbered n. -/
def state (w : ℕ → V) (k : ℕ) : ℕ → Bins k V
  | 0 => fun _ => ⊥
  | n + 1 => put (state w k n) (w n)

def failed (w : ℕ → V) (k i : ℕ) : Prop :=
  ¬ ∃ j, w i ∉ state w k i j

def retained (w : ℕ → V) (k n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => ¬ failed w k i

def ahead (w : ℕ → V) (n i : ℕ) : Prop :=
  w i ∉ Submodule.span F (w '' Set.Ioo i n)

theorem state_mono (w : ℕ → V) (k : ℕ) : Monotone (state w k) :=
  monotone_nat_of_le_succ fun i => by
    rw [state]
    exact le_put _ _

theorem state_prefix (w u : ℕ → V) (k n : ℕ)
    (h : ∀ i < n, w i = u i) : state w k n = state u k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state, state, h n (by omega), ih (fun i hi => h i (by omega))]

theorem failed_prefix (w u : ℕ → V) (k i : ℕ)
    (h : ∀ j ≤ i, w j = u j) : failed w k i ↔ failed u k i := by
  unfold failed
  rw [h i le_rfl, state_prefix w u k i (fun j hj => h j hj.le)]

variable [FiniteDimensional F V]

theorem put_bound (B : Bins k V) (x : V) :
    ∑ i, finrank F (put B x i) ≤ (∑ i, finrank F (B i)) + 1 := by
  by_cases h : ∃ j, x ∉ B j
  · let j := h.choose
    have hx : x ≠ 0 := by
      intro he
      exact h.choose_spec (congrArg (fun z => z ∈ B j) he |>.mpr (B j).zero_mem)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (B j) (Submodule.span F {x})
    rw [finrank_span_singleton hx] at hdim
    calc
      _ ≤ ∑ i, (finrank F (B i) + if i = j then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hij : i = j
        · subst i
          have hput : put B x j = B j ⊔ Submodule.span F {x} := by
            rw [put_of_exists B x h]
            simp [j]
          rw [hput, ite_eq_left rfl]
          exact le_trans (Nat.le_add_right _ _) hdim.le
        · have hput : put B x i = B i := by
            rw [put_of_exists B x h]
            simp [show i ≠ h.choose from hij]
          rw [hput, ite_eq_right hij, add_zero]
      _ = _ := by simp [Finset.sum_add_distrib]
  · rw [put_of_not_exists B x h]
    omega

theorem state_bound (w : ℕ → V) (k n : ℕ) :
    ∑ i, finrank F (state w k n i) ≤ n := by
  induction n with
  | zero =>
    simp only [state]
    exact le_of_eq (Finset.sum_eq_zero fun _ _ => finrank_bot F V)
  | succ n ih =>
    rw [state]
    exact (put_bound _ _).trans (Nat.add_le_add_right ih 1)

theorem put_inter_bound (B : Bins k V) (x : V) (W : Submodule F V)
    (hx : x ∈ W) (h : ∃ j, x ∉ B j) :
    (∑ i, finrank F ↥(B i ⊓ W)) < ∑ i, finrank F ↥(put B x i ⊓ W) := by
  apply Finset.sum_lt_sum
  · exact fun i _ => Submodule.finrank_mono (inf_le_inf_right _ (le_put B x i))
  · refine ⟨h.choose, Finset.mem_univ _, Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (inf_le_inf_right _ (le_put B x h.choose)) ?_)⟩
    intro hle
    have memPut : x ∈ put B x h.choose := by
      rw [put_of_exists B x h]
      simp only [↓reduceIte]
      exact (show Submodule.span F {x} ≤ B h.choose ⊔ Submodule.span F {x} from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton x))
    exact h.choose_spec (hle (show x ∈ put B x h.choose ⊓ W from ⟨memPut, hx⟩)).1

theorem state_inter_bound (w : ℕ → V) (k n : ℕ) (W : Submodule F V) :
    (∑ i ∈ Finset.range n, if ¬ failed w k i ∧ w i ∈ W then 1 else 0) ≤
      ∑ j, finrank F ↥(state w k n j ⊓ W) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, state]
    split
    next h =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
        (put_inter_bound _ _ W h.2 (not_not.mp h.1)))
    next =>
      rw [add_zero]
      exact ih.trans (Finset.sum_le_sum fun i _ =>
        Submodule.finrank_mono (inf_le_inf_right _ (le_put _ _ i)))

/-- Every subset of the retained columns has rank at least its size divided by k. -/
theorem retained_density (w : ℕ → V) (k n : ℕ) (s : Finset ℕ)
    (hs : s ⊆ retained w k n) :
    s.card ≤ k * finrank F ↥(Submodule.span F (w '' (s : Set ℕ))) := by
  let W := Submodule.span F (w '' (s : Set ℕ))
  have hsub : s ⊆ (Finset.range n).filter fun i => ¬ failed w k i ∧ w i ∈ W := by
    intro i hi
    obtain ⟨hin, hkeep⟩ := Finset.mem_filter.mp (hs hi)
    exact Finset.mem_filter.mpr ⟨hin, hkeep, Submodule.subset_span ⟨i, hi, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_filter]
  refine (state_inter_bound w k n W).trans ?_
  calc
    _ ≤ ∑ _j : Fin k, finrank F W :=
      Finset.sum_le_sum fun _ _ => Submodule.finrank_mono inf_le_right
    _ = _ := by simp [W]

theorem ahead_card (w : ℕ → V) (n : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < n ∧ ahead w n i) :
    s.card ≤ finrank F ↥(Submodule.span F (w '' (s : Set ℕ))) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hlt ih =>
    have hne : i ∉ s := fun hi => (lt_irrefl i) (hlt i hi)
    have hsm : ∀ j ∈ s, j < n ∧ ahead w n j :=
      fun j hj => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem hne]
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_lt (ih hsm) (Submodule.finrank_lt_finrank_of_lt ?_)
    apply lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (by simp)))
    intro hle
    have hsub : w '' (s : Set ℕ) ⊆ w '' Set.Ioo i n :=
      Set.image_mono fun j hj => ⟨hlt j hj, (hsm j hj).1⟩
    apply (hs i (Finset.mem_insert_self _ _)).2
    exact Submodule.span_mono hsub (hle (Submodule.subset_span ⟨i, Finset.mem_insert_self _ _, rfl⟩))

/-- A failed column lies in every final subspace, so only n/k failures can
    simultaneously be independent of all their future columns. -/
theorem failed_ahead_bound (w : ℕ → V) (k n : ℕ) :
    k * ((Finset.range n).filter fun i => failed w k i ∧ ahead w n i).card ≤ n := by
  let s := (Finset.range n).filter fun i => failed w k i ∧ ahead w n i
  have hs (i : ℕ) (hi : i ∈ s) : i < n ∧ failed w k i ∧ ahead w n i := by
    simpa [s] using hi
  have hc := ahead_card w n s fun i hi => ⟨(hs i hi).1, (hs i hi).2.2⟩
  have hall (j : Fin k) : s.card ≤ finrank F (state w k n j) := by
    refine hc.trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
    rintro _ ⟨i, hi, rfl⟩
    have hmem : w i ∈ state w k i j :=
      by_contra fun hm => (hs i hi).2.1 ⟨j, hm⟩
    exact state_mono w k (hs i hi).1.le j hmem
  calc
    _ = ∑ _j : Fin k, s.card := by simp [s]
    _ ≤ ∑ j, finrank F (state w k n j) := Finset.sum_le_sum fun j _ => hall j
    _ ≤ n := state_bound _ _ _

end LiouvilleProblem.Tensor
