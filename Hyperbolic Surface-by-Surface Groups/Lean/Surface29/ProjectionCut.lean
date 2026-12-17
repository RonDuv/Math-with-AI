import Surface29.ProjectionMatrix
import Mathlib.Data.Nat.Find

/-!
# Eleven consecutive cuts

This integer argument is independent of the matrix calculation. The hypothesis
on the products forces a block of eleven consecutive indices, each at least
four letters into the word, where both squared norms dominate the two fixed
absolute Hermitian values by the factor 2401.
-/
set_option autoImplicit false
namespace Surface29.Certificate

private theorem step_growth {X : ℕ → ℤ} {n i j k : ℕ}
    (hx : ∀ t, 0 ≤ X t) (hstep : ∀ t < n, X (t+1) ≤ 7 * X t)
    (hj : j ≤ i) (hi : i ≤ n) (hgap : i - j ≤ k) :
    X i ≤ 7^k * X j := by
  have h : ∀ l : ℕ, j+l ≤ n → X (j+l) ≤ 7^l * X j := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro h₁
      rw [pow_succ', mul_assoc]
      exact (hstep (j+l) (by omega)).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by decide))
  have h₁ := h (i-j) (by omega)
  rw [Nat.add_sub_of_le hj] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show (1:ℤ) ≤ 7 by decide) hgap) (hx j))

theorem eleven_cuts {X Y : ℕ → ℤ} {n : ℕ} {a b : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : ∀ t, 0 ≤ X t) (hy : ∀ t, 0 ≤ Y t)
    (hstart : X 0 = 5) (hend : Y n = 5)
    (hstep : ∀ t < n, X (t+1) ≤ 7 * X t)
    (hback : ∀ t < n, Y t ≤ 7 * Y (t+1))
    (hprod : ∀ t ≤ n, 7^20 * a * b < X t * Y t) :
    ∃ j : ℕ, 4 ≤ j ∧ j + 10 ≤ n ∧
      ∀ k ≤ 10, 2401 * a ≤ X (j+k) ∧ 2401 * b ≤ Y (j+k) := by
  have hex : ∃ i : ℕ, Y i ≤ 7^5 * b := ⟨n, by linarith only [hb, hend]⟩
  let i := Nat.find hex
  have hin : i ≤ n := Nat.find_min' hex (show Y n ≤ 7^5 * b by linarith only [hb, hend])
  have hyi : Y i ≤ 7^5 * b := Nat.find_spec hex
  have hbefore : ∀ j < i, 7^5 * b < Y j := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min hex hj)
  have hxi : 7^15 * a < X i := by
    by_contra! hbad
    have hupper := mul_le_mul hbad hyi (hy i) (by linarith only [ha])
    linarith only [hupper, hprod i hin]
  have hi : 15 ≤ i := by
    by_contra! hsmall
    have hupper := step_growth (k := 14) hx hstep (Nat.zero_le i) hin (by omega)
    rw [hstart] at hupper
    linarith only [hupper, hxi, ha]
  have hyp : 2401 * b ≤ Y i := by
    have hprev := hbefore (i-1) (by omega)
    have h := hback (i-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at h
    linarith only [hprev, h]
  refine ⟨i - 10, by omega, by omega, ?_⟩
  intro k hk
  constructor
  · have hu := step_growth (j := i - 10 + k) (k := 10) hx hstep (by omega) hin (by omega)
    linarith only [hu, hxi, ha]
  · by_cases ht : i - 10 + k = i
    · rw [ht]
      exact hyp
    · linarith only [hb, hbefore (i-10+k) (by omega)]

end Surface29.Certificate
