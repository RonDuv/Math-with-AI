import SlowGrowth.FoldingCount
import SlowGrowth.FoldingStep

/-! Accumulate the commands at the middle edge up to the next folded return to zero.
A successful traversal tests this one vector, independent of the new mask. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Fold

private theorem step_bound (e : Edges) (a : Cmd) {U y : ℕ} (hy : y ≤ U) :
    step e U a y ≤ U := by
  unfold step
  split_ifs <;> omega

private theorem hit_bound (e : Edges) (U : ℕ) (w : List Cmd) (y : ℕ) :
    hit e U w y ≤ 1 := by
  induction w generalizing y with
  | nil => rw [hit]; split <;> decide
  | cons a w ih =>
    rw [hit]
    split_ifs <;> first | apply ih | decide

theorem tau_bound (e : Edges) (U : ℕ) (w : List Cmd) : tau e U w ≤ w.length := by
  induction w with
  | nil => simp [tau]
  | cons a w ih =>
    rw [tau, List.length_cons, add_comm]
    exact Nat.add_le_add ih (hit_bound _ _ _ _)

variable (f : ℕ → V)

/-- This sum stops on touching zero. It is computed entirely in the smaller box. -/
def tally (U : ℕ) : List Cmd → ℕ → V
  | [], _ => 0
  | a :: w, y =>
    if y = 0 then 0 else gain U y a + tally U w (step (boxEdge f) U a y)

variable {U : ℕ}

/-- If the folded path fails to reach the middle, it has no gate visits to count. -/
private theorem tally_eq_zero (w : List Cmd) (y : ℕ) (hh : hit (boxEdge f) U w y = 0) :
    tally f U w y = 0 := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    by_cases h : y = 0
    · simp [tally, h]
    have h' : y ≠ U := by
      intro e
      simp [hit, e] at hh
    rw [hit, ite_eq_right h', ite_eq_right h] at hh
    simp [tally, h, gain, h', ih _ hh]

/-- An arrival in the right half forces a binary test of the tally.
The induction allows either starting half. -/
private theorem hit_test (hU : U % 2 = 1) (m : V) (w : List Cmd)
    (y : ℕ) (hy : y ≤ U) (b : Bit)
    (hh : hit (boxEdge (join f U m)) (2 * U + 1) w (slot U y b) = 1) :
    b + dot m (tally f U w y) = 1 := by
  induction w generalizing y b with
  | nil =>
    simp only [tally, dot_zero, add_zero]
    rcases bit_cases b with rfl | e
    · simp [slot, hit, show y ≠ 2 * U + 1 by omega] at hh
    exact e
  | cons a w ih =>
    by_cases h : y = 0
    · simp only [tally, h, ↓reduceIte, dot_zero, add_zero]
      rcases bit_cases b with rfl | e
      · simp [slot, hit, h] at hh
      exact e
    have hl : slot U y b ≠ 0 := by unfold slot; split <;> omega
    have hr : slot U y b ≠ 2 * U + 1 := by unfold slot; split <;> omega
    rw [hit, ite_eq_right hr, ite_eq_right hl, step_slot f m a hU hy] at hh
    rw [tally, ite_eq_right h, dot_add, ← add_assoc]
    exact ih _ (step_bound _ _ hy) _ hh

private theorem first_step (hU : U % 2 = 1) (m : V) (a : Cmd) :
    step (boxEdge (join f U m)) (2 * U + 1) a 0 = step (boxEdge f) U a 0 := by
  simpa [slot, gain, show 0 ≠ U by omega, dot_zero] using
    step_slot f m a hU (Nat.zero_le U) 0

private theorem departure (hU : U % 2 = 1) (a : Cmd) (w : List Cmd) :
    (∑ m : Mask, hit (boxEdge (join f U m.val)) (2 * U + 1) w
      (step (boxEdge (join f U m.val)) (2 * U + 1) a 0)) ≤
    128 * hit (boxEdge f) U w (step (boxEdge f) U a 0) := by
  simp only [first_step f hU]
  let y := step (boxEdge f) U a 0
  have hy : y ≤ U := step_bound _ _ (Nat.zero_le _)
  apply le_trans (b := ∑ m : Mask, if dot m.val (tally f U w y) = 1 then 1 else 0)
  · apply Finset.sum_le_sum
    intro m _
    have hb := hit_bound (boxEdge (join f U m.val)) (2 * U + 1) w y
    by_cases hh : hit (boxEdge (join f U m.val)) (2 * U + 1) w y = 1
    · have he := hit_test f hU m.val w y hy 0 (by simpa [slot] using hh)
      simp only [zero_add] at he
      rw [ite_eq_left he]
      exact hb
    change hit (boxEdge (join f U m.val)) (2 * U + 1) w y ≤ _
    omega
  · by_cases hh : hit (boxEdge f) U w y = 0
    · simp [tally_eq_zero f w y hh, dot_zero, show (0 : Bit) ≠ 1 by decide]
    exact le_trans (mask_count _) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hh))

/-- Summing over departure times gives the single-stage estimate. -/
theorem join_sum (hU : U % 2 = 1) (w : List Cmd) :
    (∑ m : Mask, tau (boxEdge (join f U m.val)) (2 * U + 1) w) ≤
    128 * tau (boxEdge f) U w := by
  induction w with
  | nil => simp [tau]
  | cons a w ih =>
    simp only [tau, Finset.sum_add_distrib, mul_add]
    exact Nat.add_le_add (departure f hU a w) ih

end SlowGrowth.Path.Fold
