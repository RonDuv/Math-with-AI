module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Degree levels in a rational function space -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Matrix Polynomial
noncomputable section

variable {k : Type*} [Field k] {ι : Type*}

/-- Strict degree bound, including zero by convention. -/
def Below (n : ℤ) (x : RatFunc k) : Prop := x = 0 ∨ x.intDegree < n

theorem below_zero (n : ℤ) : Below n (0 : RatFunc k) := Or.inl rfl

namespace Below

variable {x y : RatFunc k} {m n : ℤ}

theorem mono (h : Below n x) (u : n ≤ m) : Below m x :=
  h.imp_right fun hx => hx.trans_le u

theorem add (h : Below n x) (g : Below n y) : Below n (x + y) := by
  rcases h with (rfl|h)
  · simpa using g
  rcases g with (rfl|g)
  · rw [add_zero]
    exact Or.inr h
  by_cases e : x + y = 0
  · exact Or.inl e
  exact Or.inr ((RatFunc.intDegree_add_le e).trans_lt (max_lt h g))

theorem neg (h : Below n x) : Below n (-x) := by
  simpa [Below, RatFunc.intDegree_neg] using h

theorem sub (h : Below n x) (g : Below n y) : Below n (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem mul_left (h : Below n x) (g : y.intDegree ≤ m) : Below (n + m) (y * x) := by
  by_cases hy : y = 0
  · simp [Below, hy]
  rcases h with (rfl|h)
  · simp [Below]
  by_cases hx : x = 0
  · simp [Below, hx]
  exact Or.inr (by rw [RatFunc.intDegree_mul hy hx]; omega)

theorem div (h : Below n x) (g : y ≠ 0) : Below (n - y.intDegree) (x / y) := by
  rcases h with (rfl|h)
  · simp [Below]
  by_cases hx : x = 0
  · simp [Below, hx]
  exact Or.inr (by rw [RatFunc.intDegree_div hx g]; omega)

end Below

theorem below_sum {n : ℤ} {s : Finset ι} {f : ι → RatFunc k}
    (h : ∀ i ∈ s, Below n (f i)) : Below n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (below_zero (k := k) n)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Vectors whose rational functions have degree strictly less than n. -/
def level (k ι : Type*) [Field k] (n : ℤ) : Submodule k (ι → RatFunc k) where
  carrier := {v | ∀ i, Below n (v i)}
  zero_mem' := fun _ => below_zero n
  add_mem' h g i := (h i).add (g i)
  smul_mem' a v h i := by
    rw [Pi.smul_apply, Algebra.smul_def, RatFunc.algebraMap_eq_C]
    simpa using (h i).mul_left (RatFunc.intDegree_C a).le

theorem mem_level {n : ℤ} {v : ι → RatFunc k} :
    v ∈ level k ι n ↔ ∀ i, Below n (v i) := Iff.rfl

theorem intDegree_add_bound {x y : RatFunc k} {n : ℤ}
    (hn : 0 ≤ n) (hx : x.intDegree ≤ n) (hy : y.intDegree ≤ n) :
    (x+y).intDegree ≤ n := by
  by_cases he : x+y = 0
  · simpa [he] using hn
  exact (RatFunc.intDegree_add_le he).trans (max_le hx hy)

theorem intDegree_mul_bound {x y : RatFunc k} {m n : ℤ}
    (hn : 0 ≤ m+n) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ n) :
    (x*y).intDegree ≤ m+n := by
  by_cases he : x = 0
  · simpa [he] using hn
  by_cases hy' : y = 0
  · simpa [hy'] using hn
  rw [RatFunc.intDegree_mul he hy']
  exact add_le_add hx hy

/-- Rational functions of nonpositive degree form a subring. -/
def boundedRing (k : Type*) [Field k] : Subring (RatFunc k) where
  carrier := {x | x.intDegree ≤ 0}
  zero_mem' := RatFunc.intDegree_zero.le
  one_mem' := RatFunc.intDegree_one.le
  add_mem' h g := intDegree_add_bound le_rfl h g
  neg_mem' := by
    intro x h
    change (-x).intDegree ≤ 0
    rw [RatFunc.intDegree_neg]
    exact h
  mul_mem' := by
    intro x y hx hy
    change (x*y).intDegree ≤ 0
    exact (intDegree_mul_bound (by decide : (0 : ℤ) ≤ 0+0) hx hy)

theorem mem_boundedRing {x : RatFunc k} :
    x ∈ boundedRing k ↔ x.intDegree ≤ 0 := Iff.rfl

theorem poly_inj {f g : k[X]} :
    algebraMap k[X] (RatFunc k) f = algebraMap k[X] (RatFunc k) g ↔ f = g :=
  (RatFunc.algebraMap_injective k).eq_iff

@[simp] theorem poly_zero {f : k[X]} :
    algebraMap k[X] (RatFunc k) f = 0 ↔ f = 0 := by
  rw [← map_zero (algebraMap k[X] (RatFunc k)), poly_inj]

theorem below_poly_zero_iff {f : k[X]} :
    Below 0 (algebraMap k[X] (RatFunc k) f) ↔ f = 0 := by
  simp [Below, RatFunc.intDegree_polynomial]

theorem below_poly_iff {f : k[X]} {n : ℕ} :
    Below n (algebraMap k[X] (RatFunc k) f) ↔ f ∈ degreeLT k n := by
  by_cases h : f = 0
  · simp [h, Below]
  simp [Below, RatFunc.intDegree_polynomial, h, mem_degreeLT, degree_eq_natDegree h]

/-- Remove the polynomial part, leaving a strictly negative degree error. -/
theorem exists_poly_below_zero (x : RatFunc k) :
    ∃ f : k[X], Below 0 (x - algebraMap k[X] (RatFunc k) f) := by
  let a := algebraMap k[X] (RatFunc k)
  refine ⟨x.num / x.denom, ?_⟩
  have hd : a x.denom ≠ 0 := by simpa [a] using x.denom_ne_zero
  have he : x - a (x.num / x.denom) = a (x.num % x.denom) / a x.denom := by
    have hnum : a x.num = a (x.num % x.denom) + a x.denom * a (x.num / x.denom) := by
      rw [← map_mul, ← map_add, EuclideanDomain.mod_add_div]
    have hx : a x.num / a x.denom = x := RatFunc.num_div_denom x
    rw [hnum] at hx
    rw [add_div, mul_div_cancel_left₀ _ hd] at hx
    exact sub_eq_iff_eq_add.mpr hx.symm
  rw [he]
  by_cases hx : x.num % x.denom = 0
  · simp [Below, hx]
  have hm : a (x.num % x.denom) ≠ 0 := by simpa [a] using hx
  right
  rw [RatFunc.intDegree_div hm hd, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  have ht := Polynomial.degree_mod_lt x.num x.denom_ne_zero
  rw [degree_eq_natDegree hx, degree_eq_natDegree x.denom_ne_zero] at ht
  have : (x.num % x.denom).natDegree < x.denom.natDegree := by exact_mod_cast ht
  omega

end

end LiouvilleProblem.Exterior
