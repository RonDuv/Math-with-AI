import Tensor.Contamination

/-! Repetitions among successive positions on a finite additive group. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical
variable {G : Type} [AddCommGroup G] {n : ℕ}

def position (z : Fin n → G) (i : Fin (n+1)) : G :=
  ((List.ofFn z).take i.val).sum

@[simp] theorem position_zero (z : Fin n → G) : position z 0 = 0 := by simp [position]

theorem position_cons (x : G) (z : Fin n → G) (i : Fin (n+1)) :
    position (Fin.cons x z) i.succ = x + position z i := by
  simp [position]

def hit (z : Fin n → G) (t : G) : ℝ := ∑ i : Fin n, flag (position z i.succ = t)

def duplicate (z : Fin n → G) (i : Fin (n+1)) : Prop :=
  ∃ j, j < i ∧ position z j = position z i

def collisions (z : Fin n → G) : ℝ := ∑ i, flag (duplicate z i)

theorem first_unique (z : Fin n → G) : ¬duplicate z 0 := by
  rintro ⟨j,hj,_⟩
  exact Nat.not_lt_zero _ hj

theorem hit_cons (x : G) (z : Fin n → G) (t : G) :
    hit (Fin.cons x z) t = flag (x=t) + hit z (t-x) := by
  rw [hit, Fin.sum_univ_succ]
  simp only [position_cons, position_zero, add_zero, hit, eq_sub_iff_add_eq']

theorem duplicate_cons (x : G) (z : Fin n → G) (i : Fin (n+1)) :
    duplicate (Fin.cons x z) i.succ →
      duplicate z i ∨ position (Fin.cons x z) i.succ = 0 := by
  rintro ⟨j,hj,he⟩
  cases j using Fin.cases with
  | zero =>
    right
    rw [position_zero] at he
    exact he.symm
  | succ j =>
    left
    rw [position_cons, position_cons] at he
    exact ⟨j, Fin.succ_lt_succ_iff.mp hj, add_left_cancel he⟩

theorem collisions_cons (x : G) (z : Fin n → G) :
    collisions (Fin.cons x z) ≤ collisions z + hit (Fin.cons x z) 0 := by
  rw [collisions, Fin.sum_univ_succ, flag, ite_eq_right (first_unique _), zero_add,
    collisions, hit, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : duplicate (Fin.cons x z) i.succ
  · rw [flag, ite_eq_left h]
    rcases duplicate_cons _ _ _ h with hx | hx
    · rw [flag, ite_eq_left hx]
      exact le_add_of_nonneg_right (flag_nonneg _)
    · rw [show flag (position (Fin.cons x z) i.succ = 0) = 1 by simp [flag,hx]]
      exact le_add_of_nonneg_left (flag_nonneg _)
  · rw [flag, ite_eq_right h]
    exact add_nonneg (flag_nonneg _) (flag_nonneg _)

theorem injective_fresh (z : Fin n → G) (s : Finset (Fin (n+1)))
    (h : ∀ i ∈ s, ¬duplicate z i) :
    Function.Injective (fun i : s => position z i.val) := by
  intro i j he
  apply Subtype.ext
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact (h _ j.property ⟨_,hij,he⟩).elim
  · exact hij
  · exact (h _ i.property ⟨_,hij,he.symm⟩).elim

namespace Law
variable [Fintype G] (p : Law G)

theorem E_hit (n : ℕ) (t : G) :
    (p.iid n).E (fun z => hit z t) = ∑ i ∈ Finset.range n, p.prob (i+1) t := by
  induction n generalizing t with
  | zero => simp [E_zero, hit]
  | succ n ih =>
    rw [E_cons]
    simp only [hit_cons, E_add, E_const, ih]
    rw [E_eq_flag, E_sum p (Finset.range n) (fun i x => p.prob (i+1) (t-x)),
      Finset.sum_range_succ']
    have h : p.prob 1 t = p.wt t := by
      rw [prob]
      simpa [prob, eq_sub_iff_add_eq'] using p.E_eq_flag t
    rw [Nat.zero_add, h, add_comm]
    rfl

theorem E_collisions_succ (n : ℕ) :
    (p.iid (n+1)).E collisions ≤ (p.iid n).E collisions + (p.iid (n+1)).E (fun z => hit z 0) := by
  rw [E_cons, E_cons p (fun z => hit z 0)]
  have h (x : G) :
      (p.iid n).E (fun z => collisions (Fin.cons x z)) ≤
        (p.iid n).E collisions + (p.iid n).E (fun z => hit (Fin.cons x z) 0) := by
    rw [← E_add]
    exact (p.iid n).E_le (fun z => collisions_cons x z)
  have he := p.E_le h
  rwa [E_add, E_const] at he

theorem E_collisions (n : ℕ) :
    (p.iid n).E collisions ≤ n * (∑ i ∈ Finset.range n, p.prob (i+1) 0) := by
  induction n with
  | zero =>
    rw [E_zero]
    have h : collisions (G := G) (n := 0) Fin.elim0 = 0 := by
      simp [collisions,flag,first_unique]
    simp [h]
  | succ n ih =>
    refine (p.E_collisions_succ n).trans ?_
    rw [E_hit, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add (ih.trans ?_) le_rfl
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (p.prob_nn _ _)

end Law
end LiouvilleProblem.Tensor
