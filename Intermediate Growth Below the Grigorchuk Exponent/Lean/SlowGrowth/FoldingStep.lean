import SlowGrowth.FoldingDot

/-! A single path step in a box formed by joining a box to its reflection. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Fold

/-- Two boxes with slots 0 through U are joined by the gate at edge U.
Only the internal edge indices in either box affect the motion. -/
def join (f : ℕ → V) (U : ℕ) (m : V) (i : ℕ) : V :=
  if i < U then f i else if i = U then m else f (2 * U - i)

theorem join_ne {f : ℕ → V} {m : V} (hf : ∀ i, f i ≠ 0) (hm : m ≠ 0) (U i : ℕ) :
    join f U m i ≠ 0 := by
  unfold join
  split_ifs <;> first | apply hf | exact hm

/-- A position consists of a folded coordinate and a bit indicating the half. -/
def slot (U y : ℕ) (b : Bit) : ℕ :=
  if b = 0 then y else 2 * U + 1 - y

/-- Increment to the accumulated vector whose evaluation detects changes of half. -/
def gain (U y : ℕ) (a : Cmd) : V :=
  if y = U then a.elim 0 Prod.fst else 0

variable (f : ℕ → V) (m : V) (a : Cmd) {U y : ℕ}

private theorem left_edge (hy : y < U) :
    boxEdge (join f U m) a y ↔ boxEdge f a y := by
  cases a <;> simp [boxEdge, join, hy]

private theorem right_edge (hy : y < U) :
    boxEdge (join f U m) a (2 * U - y) ↔ boxEdge f a y := by
  have h : U < 2 * U - y := by omega
  have e : 2 * U - (2 * U - y) = y := by omega
  have p : (2 * U - y) % 2 = y % 2 := by omega
  cases a <;> simp [boxEdge, join, not_lt.mpr h.le, h.ne', e, p]

private theorem disjoint (hy : 0 < y) (h : boxEdge f a y) : ¬ boxEdge f a (y - 1) := by
  cases a <;> simp only [boxEdge] at * <;> omega

private theorem step_left (hy : y < U) :
    step (boxEdge (join f U m)) (2 * U + 1) a y = step (boxEdge f) U a y := by
  have h : y < 2 * U + 1 := by omega
  simp only [step, h, hy, left_edge f m a hy, left_edge f m a (show y - 1 < U by omega)]

private theorem step_right (hy : y < U) :
    step (boxEdge (join f U m)) (2 * U + 1) a (2 * U + 1 - y) =
      2 * U + 1 - step (boxEdge f) U a y := by
  have hr : (2 * U + 1 - y < 2 * U + 1 ∧ boxEdge (join f U m) a (2 * U + 1 - y)) ↔
      0 < y ∧ boxEdge f a (y - 1) := by
    by_cases h0 : y = 0
    · simp [h0]
    have e : 2 * U + 1 - y = 2 * U - (y - 1) := by omega
    rw [e, right_edge f m a (show y - 1 < U by omega)]
    simp [show 2 * U - (y - 1) < 2 * U + 1 by omega, Nat.pos_of_ne_zero h0]
  have hl : (0 < 2 * U + 1 - y ∧ boxEdge (join f U m) a (2 * U + 1 - y - 1)) ↔
      boxEdge f a y := by
    rw [show 2 * U + 1 - y - 1 = 2 * U - y by omega, right_edge f m a hy]
    simp [show 0 < 2 * U + 1 - y by omega]
  simp only [step, hr, hl, hy, true_and]
  by_cases he : boxEdge f a y
  · have hd : ¬ (0 < y ∧ boxEdge f a (y - 1)) := fun h => disjoint f a h.1 he h.2
    rw [ite_eq_right hd, ite_eq_left he, ite_eq_left he]
    omega
  rw [ite_eq_right he, ite_eq_right he]
  split_ifs <;> omega

private theorem step_gate (hU : U % 2 = 1) (b : Bit) :
    step (boxEdge (join f U m)) (2 * U + 1) a (slot U U b) =
      slot U (step (boxEdge f) U a U) (b + dot m (gain U U a)) := by
  have h0 : 0 < U := by omega
  have h1 : U < 2 * U + 1 := by omega
  have h2 : U + 1 < 2 * U + 1 := by omega
  have h3 : (U - 1) % 2 = 0 := by omega
  have h4 : (U + 1) % 2 = 0 := by omega
  have h5 : 2 * U + 1 - U = U + 1 := by omega
  have hbit : (1 : Bit) ≠ 0 := by decide
  cases a with
  | none =>
    rcases bit_cases b with rfl | rfl <;>
      simp [slot, step, boxEdge, gain, dot_zero, h0, h1, h2, h3, h4, h5, hU, hbit]
    omega
  | some h =>
    rcases bit_cases b with rfl | rfl <;>
      rcases bit_cases (dot m h.1) with hm | hm <;>
      simp [slot, step, boxEdge, join, gain, h1, h2, h3, h4, h5, hU, hm, hbit, hbit.symm,
        bit_add_self]

/-- Each doubled step projects to the smaller step, independent of the new mask.
The only dependence on the mask is the evaluation of the gain vector. -/
theorem step_slot (hU : U % 2 = 1) (hy : y ≤ U) (b : Bit) :
    step (boxEdge (join f U m)) (2 * U + 1) a (slot U y b) =
      slot U (step (boxEdge f) U a y) (b + dot m (gain U y a)) := by
  rcases hy.eq_or_lt with rfl | h
  · apply step_gate f m a hU
  rw [gain, ite_eq_right h.ne, dot_zero, add_zero]
  rcases bit_cases b with rfl | rfl
  · simpa [slot] using step_left f m a h
  · simpa [slot, show (1 : Bit) ≠ 0 by decide] using step_right f m a h

end SlowGrowth.Path.Fold
