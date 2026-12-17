module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Exact estimates for positive subset sums of a centered integer list -/

@[expose] public section

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def flip (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

omit [Fintype ι] in
private theorem flip_flip (i : ι) (s : Finset ι) : flip i (flip i s) = s := by
  by_cases h : i ∈ s <;> simp [flip, h]

private def switch (i : ι) : Finset ι ≃ Finset ι :=
  ⟨flip i, flip i, flip_flip i, flip_flip i⟩

private def sig (i : ι) (s : Finset ι) : ℤ := if i ∈ s then 1 else -1

omit [Fintype ι] in
private theorem sig_switch (i : ι) (s : Finset ι) :
    sig i (switch i s) = -sig i s := by
  change sig i (flip i s) = _
  by_cases h : i ∈ s <;> simp [sig, flip, h]

omit [Fintype ι] in
private theorem sig_switch_ne {i j : ι} (h : i ≠ j) (s : Finset ι) :
    sig j (switch i s) = sig j s := by
  change sig j (flip i s) = _
  by_cases h' : i ∈ s <;> simp [sig, flip, h', Ne.symm h]

private theorem sum_sig (i : ι) : ∑ s, sig i s = 0 := by
  have h := (switch i).sum_comp (sig i)
  simp only [sig_switch, sum_neg_distrib] at h
  omega

private theorem sum_sig_mul (i j : ι) :
    ∑ s, sig i s * sig j s = if i = j then (Fintype.card (Finset ι) : ℤ) else 0 := by
  by_cases h : i = j
  · subst j
    have hi : ∀ s, sig i s * sig i s = 1 := fun s => by
      by_cases hs : i ∈ s <;> simp [sig, hs]
    simp [hi]
  · rw [ite_eq_right h]
    have e := (switch i).sum_comp (fun s => sig i s * sig j s)
    simp only [sig_switch, sig_switch_ne h, neg_mul, sum_neg_distrib] at e
    omega

private def score (a : ι → ℤ) (s : Finset ι) := ∑ i, sig i s * a i

private theorem score_subset {a : ι → ℤ} (h : ∑ i, a i = 0) (s : Finset ι) :
    score a s = 2 * ∑ i ∈ s, a i := by
  calc
    _ = ∑ i, (2 * (if i ∈ s then a i else 0) - a i) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [sig, hi]
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, h, sub_zero, sum_ite_mem, univ_inter]

private theorem sum_score (a : ι → ℤ) : ∑ s, score a s = 0 := by
  unfold score
  rw [sum_comm]
  simp [← sum_mul, sum_sig]

private theorem score_covariance (a : ι → ℤ) (i : ι) :
    ∑ s, sig i s * score a s = (Fintype.card (Finset ι) : ℤ) * a i := by
  simp only [score, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, sum_sig_mul]

private theorem score_second (a : ι → ℤ) :
    ∑ s, (score a s) ^ 2 = (Fintype.card (Finset ι) : ℤ) * ∑ i, a i ^ 2 := by
  calc
    _ = ∑ s, ∑ i, (sig i s * score a s) * a i := by
      apply sum_congr rfl
      intro s _
      rw [sq]
      conv_lhs => lhs; unfold score
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← sum_mul, score_covariance]
      ring

/-- Dimension change after passing to the sum of all exterior powers. -/
def positiveSums (a : ι → ℤ) : ℕ := ∑ s : Finset ι, (∑ i ∈ s, a i).toNat

private theorem score_abs {a : ι → ℤ} (h : ∑ i, a i = 0) :
    ∑ s, |score a s| = 4 * (positiveSums a : ℤ) := by
  have h' : ∀ s, |score a s| = 4 * ((∑ i ∈ s, a i).toNat : ℤ) - score a s := by
    intro s
    rw [score_subset h]
    rcases le_total 0 (∑ i ∈ s, a i) with hs | hs
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  simp only [h', sum_sub_distrib, sum_score, sub_zero, positiveSums, Nat.cast_sum,
    ← mul_sum]

theorem positiveSums_lower {a : ι → ℤ} (h : ∑ i, a i = 0) (i : ι) :
    (Fintype.card (Finset ι) : ℤ) * a i ≤ 4 * (positiveSums a : ℤ) := by
  rw [← score_covariance, ← score_abs h]
  apply sum_le_sum
  intro s _
  by_cases hs : i ∈ s
  · simpa [sig, hs] using le_abs_self (score a s)
  · simpa [sig, hs] using neg_le_abs (score a s)

theorem positiveSums_upper {a : ι → ℤ} (h : ∑ i, a i = 0) :
    (4 * (positiveSums a : ℤ)) ^ 2 ≤ (Fintype.card (Finset ι) : ℤ) ^ 2 * ∑ i, a i ^ 2 := by
  have e := sum_mul_sq_le_sq_mul_sq (univ : Finset (Finset ι))
    (fun _ => (1 : ℤ)) (fun s => |score a s|)
  simp only [one_mul, one_pow, sq_abs, score_abs h, score_second, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at e
  rw [sq (Fintype.card (Finset ι) : ℤ), mul_assoc]
  exact e

theorem positiveSums_bound {a : ι → ℤ} (h : ∑ i, a i = 0) {m l : ℕ}
    (ha : ∀ i, |a i| ≤ m) (hl : ∑ i, (a i).toNat ≤ l) :
    (4 * (positiveSums a : ℤ)) ^ 2 ≤ (Fintype.card (Finset ι) : ℤ) ^ 2 * (2 * l * m) := by
  apply (positiveSums_upper h).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hsum : ∑ i, |a i| ≤ 2 * (l : ℤ) := by
    have he : ∀ i, |a i| = 2 * ((a i).toNat : ℤ) - a i := by
      intro i
      rcases le_total 0 (a i) with hi | hi
      · rw [abs_of_nonneg hi]
        omega
      · rw [abs_of_nonpos hi]
        omega
    simp only [he, sum_sub_distrib, h, sub_zero, ← mul_sum, ← Nat.cast_sum]
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (Int.natCast_nonneg m))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)

end LiouvilleProblem.Exterior
