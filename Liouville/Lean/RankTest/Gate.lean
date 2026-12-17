import RankTest.Parity
import Exterior.Detector

/-! The polynomial shear and the regular representation of the parity group. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Bank
open Polynomial Matrix Classical RankTest

@[instance_reducible] def indexOrder (N : ℕ) : LinearOrder (H N) :=
  LinearOrder.lift' (Fintype.equivFin (H N)) (Fintype.equivFin (H N)).injective

attribute [local instance] indexOrder

local instance (priority := 2000) orderDec (N : ℕ) : DecidableEq (H N) :=
  (indexOrder N).toDecidableEq

abbrev Mat (N : ℕ) (k : Type) [Field k] := Matrix (H N) (H N) k[X]

variable {N : ℕ} {k : Type} [Field k]

def move (z : H N) : Mat N k :=
  Matrix.of fun i j => if i = z + j then 1 else 0

def shear (N : ℕ) (b : k) : Mat N k :=
  1 + Matrix.of fun i j => if i = 0 ∧ passes j then X * C b else 0

def gate (a : Letter N k) : Mat N k :=
  if tick a then shear N a.2 else move (flip a)

def prod (l : List (Letter N k)) : Mat N k := (l.map gate).prod

@[simp] theorem prod_nil : prod ([] : List (Letter N k)) = 1 := rfl
@[simp] theorem prod_single (a : Letter N k) : prod [a] = gate a := by simp [prod]
@[simp] theorem prod_append (l u : List (Letter N k)) :
    prod (l ++ u) = prod l * prod u := by simp [prod]

theorem move_mul (A : Mat N k) (z i j : H N) :
    (A * move (k := k) z) i j = A i (z+j) := by
  simp [Matrix.mul_apply, move]

theorem shear_mul (A : Mat N k) (b : k) (i j : H N) :
    (A * shear N b) i j = A i j + if passes j then A i 0 * (X * C b) else 0 := by
  rw [shear, mul_add, mul_one, Matrix.add_apply]
  by_cases h : passes j <;> simp [Matrix.mul_apply, h]


theorem neg_eq (x : H N) : x+x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

theorem gate_sq [CharP k 2] (hn : 0 < N) (a : Letter N k) : gate a * gate a = 1 := by
  unfold gate
  split
  · ext i j
    rw [shear_mul]
    have h0 := zero_rejected hn
    by_cases hj : passes j
    · by_cases hi : i = 0
      · subst i
        have hj0 : (0 : H N) ≠ j := fun h => h0 (h.symm ▸ hj)
        simp [shear, hj, h0, hj0, CharTwo.add_self_eq_zero]
      · simp [shear, hi, Matrix.one_apply]
    · simp [shear, hj]
  · ext i j
    rw [move_mul]
    simp [move, ← add_assoc, neg_eq, Matrix.one_apply]

theorem gate_row (a : Letter N k) :
    Exterior.RowStep 0 (gate a) := by
  intro i j
  unfold gate
  split
  · simp only [shear, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
    apply natDegree_add_le_of_degree_le
    · split <;> simp
    · split
      next h =>
        rw [ite_eq_left h.1]
        exact natDegree_mul_le.trans (by simp)
      · simp
  · simp only [move, Matrix.of_apply]
    split <;> simp

/-- The constant term ignores the shears. -/
theorem prod_constant (l : List (Letter N k)) (i j : H N) :
    constantCoeff (prod l i j) = if i = parity l + j then 1 else 0 := by
  induction l using List.reverseRecOn generalizing j with
  | nil => simp [Matrix.one_apply]
  | append_singleton l a ih =>
    rw [prod_append, prod_single, parity_append, parity_cons, parity_nil, add_zero]
    unfold gate
    split
    next h =>
      rw [shear_mul]
      have hz : flip a = 0 := by simp [flip, h]
      rw [hz, add_zero]
      rw [map_add]
      split <;> rw [ih] <;> simp
    · rw [move_mul, ih, add_assoc]


/-- A scalar accepted at the next selected tick multiplies the carried column by X. -/
def feedback (B : Mat N k) (j : H N) : k[X] :=
  ∑ i : H N, if passes i then B i j else 0

theorem feedback_ne (l : List (Letter N k)) (h : passes (parity l)) :
    feedback (prod l) 0 ≠ 0 := by
  have he : constantCoeff (feedback (prod l) 0) = 1 := by
    rw [feedback, map_sum]
    rw [Finset.sum_eq_single (parity l)]
    · rw [ite_eq_left h, prod_constant]
      simp
    · intro i _ hi
      split
      · rw [prod_constant]
        simp [hi]
      · simp
    · simp
  exact fun hz => by simp [hz] at he

theorem shear_between (A B : Mat N k) (b : k) (i j : H N) :
    (A * shear N b * B) i j = (A * B) i j + A i 0 * (X * C b) * feedback B j := by
  rw [Matrix.mul_apply, Matrix.mul_apply (M := A), feedback, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [shear_mul, add_mul]
  split <;> simp

end LiouvilleProblem.Bank
