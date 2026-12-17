import Problem
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Real estimates for the entropy recurrence. Writing the powers with exp and log
lets us prove the tangent inequality directly from 1 + x ≤ exp x.
-/
set_option autoImplicit false
open Finset Real

noncomputable section
namespace SlowGrowth.Entropy

def a : ℝ := 16 / 21

/-- The power with exponent 16/21, including its value at zero. -/
def power (n : ℕ) : ℝ := if n = 0 then 0 else exp (a * log n)

theorem power_pos {n : ℕ} (hn : 0 < n) : power n = exp (a * log n) :=
  ite_eq_right hn.ne'

theorem one_le_power {n : ℕ} (hn : 0 < n) : 1 ≤ power n := by
  rw [power_pos hn]
  exact one_le_exp (mul_nonneg (by norm_num [a]) (log_nonneg (Nat.one_le_cast.mpr hn)))

/-- The tangent bound at 1, using positive inputs written as exponentials. -/
private theorem tangent_exp (x : ℝ) : exp (a * x) ≤ a * exp x + (1 - a) := by
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (x - a*x))
    (show 0 ≤ a by norm_num [a])
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(a*x)))
    (show 0 ≤ 1 - a by norm_num [a])
  have h : 1 ≤ a * exp (x - a*x) + (1-a) * exp (-(a*x)) := by linarith
  calc
    exp (a * x) = 1 * exp (a * x) := (one_mul _).symm
    _ ≤ (a * exp (x - a*x) + (1-a) * exp (-(a*x))) * exp (a * x) :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = _ := by
      rw [add_mul, mul_assoc, mul_assoc (1-a), ← exp_add, ← exp_add, sub_add_cancel,
        neg_add_cancel, exp_zero, mul_one]

private theorem tangent (n : ℕ) {y : ℝ} (hy : 0 < y) :
    power n ≤ (a / y * n + (1 - a)) * exp (a * log y) := by
  by_cases hn : n = 0
  · subst n
    simp only [power, ite_true, Nat.cast_zero, mul_zero, zero_add]
    exact mul_nonneg (by norm_num [a]) (exp_pos _).le
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h := mul_le_mul_of_nonneg_right (tangent_exp (log n - log y)) (exp_pos (a * log y)).le
  rw [← exp_add, show a * (log n - log y) + a * log y = a * log n by ring,
    exp_sub, exp_log hn', exp_log hy] at h
  rw [power_pos (Nat.pos_of_ne_zero hn)]
  convert h using 1
  ring

/-- The factor d^(1-a)ρ^a. -/
def coeff (ρ d : ℝ) : ℝ := d * exp (a * log (ρ / d))

theorem slack {ρ d : ℝ} (hρ : 0 < ρ) (hd : 1 ≤ d) (hs : ρ ^ 16 * d ^ 5 < 1) :
    ρ < 1 ∧ coeff ρ d < 1 := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have h := log_lt_log (show 0 < ρ ^ 16 * d ^ 5 from
    mul_pos (pow_pos hρ _) (pow_pos hd' _)) hs
  rw [log_mul (pow_pos hρ _).ne' (pow_pos hd' _).ne', log_pow, log_pow, log_one] at h
  norm_num at h
  constructor
  · apply (log_lt_log_iff hρ zero_lt_one).mp
    rw [log_one]
    linarith [log_nonneg hd]
  · apply (log_lt_log_iff (mul_pos hd' (exp_pos _)) zero_lt_one).mp
    rw [log_mul hd'.ne' (exp_pos _).ne', log_exp, log_div hρ.ne' hd'.ne', log_one, a]
    linarith

/-- Concavity at the maximum allowed average section length. -/
theorem sum_power {I : Type} [Fintype I] [Nonempty I] {ρ : ℝ} (hρ : 0 < ρ)
    {n : ℕ} (hn : 0 < n) (len : I → ℕ)
    (hlen : ((∑ i, len i : ℕ) : ℝ) ≤ ρ * n) :
    ∑ i, power (len i) ≤ coeff ρ (Fintype.card I) * power n := by
  let d : ℝ := Fintype.card I
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let y : ℝ := ρ / d * n
  have hy : 0 < y := mul_pos (div_pos hρ hd) hn'
  have hsum : (∑ i, (len i : ℝ)) ≤ y * d := by
    rw [← Nat.cast_sum]
    unfold y
    rw [mul_right_comm, div_mul_cancel₀ ρ hd.ne']
    exact hlen
  have htotal : ∑ i, (a / y * (len i : ℝ) + (1-a)) ≤ d := by
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hsum
      (div_nonneg (show 0 ≤ a by norm_num [a]) hy.le)
    rw [← mul_assoc, div_mul_cancel₀ a hy.ne'] at h
    change _ + d * (1-a) ≤ d
    linarith
  calc
    ∑ i, power (len i) ≤ ∑ i, (a / y * (len i : ℝ) + (1-a)) * exp (a * log y) :=
      sum_le_sum fun i _ => tangent (len i) hy
    _ ≤ d * exp (a * log y) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right htotal (exp_pos _).le
    _ = _ := by
      change d * exp (a * log (ρ / d * n)) = coeff ρ d * power n
      rw [power_pos hn, coeff, log_mul (div_pos hρ hd).ne' hn'.ne', mul_add, exp_add, mul_assoc]

/-- A uniform bound for the polynomial overhead in the recurrence. -/
theorem overhead {n K : ℕ} (hn : 0 < n) (hK : 0 < K) (d : ℕ) :
    log (K : ℝ) + (d : ℝ) * log ((n : ℝ) + 1) ≤
      (log (K : ℝ) + d * 2) * power n := by
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog : log ((n : ℝ) + 1) ≤ 2 * power n := by
    have h := log_le_log (show 0 < (n : ℝ) + 1 by linarith)
      (show (n : ℝ) + 1 ≤ 2 * n by linarith)
    rw [log_mul (by norm_num) (by linarith)] at h
    rw [power_pos hn, a]
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num), log_nonneg hn',
      add_one_le_exp (16 / 21 * log n)]
  rw [add_mul, mul_assoc (d : ℝ)]
  exact add_le_add
    (le_mul_of_one_le_right (log_nonneg (Nat.one_le_cast.mpr hK)) (one_le_power hn))
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))

/-- Exact comparison with the real root in the target. -/
theorem benchmark :
    ∃ r : ℝ, 2 < r ∧ r ^ 3 = r ^ 2 + 2 * r + 4 ∧ 13 / 17 < log 2 / log r := by
  let f := fun x : ℝ => x ^ 3 - x ^ 2 - 2 * x - 4
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hz : (0 : ℝ) ∈ Set.Ioo (f 2) (f (247 / 100)) := by
    constructor <;> norm_num [f]
  obtain ⟨r, ⟨hr, hr'⟩, he⟩ := intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 247 / 100)
    hf.continuousOn hz
  refine ⟨r, hr, ?_, ?_⟩
  · unfold f at he
    linarith
  · have hr0 : 0 < r := by linarith
    have hc : r ^ 13 < (2 : ℝ) ^ 17 := by
      exact (pow_lt_pow_left₀ hr' hr0.le (by decide : 13 ≠ 0)).trans
        (by norm_num : (247 / 100 : ℝ) ^ 13 < 2 ^ 17)
    have h := log_lt_log (pow_pos hr0 _) hc
    rw [log_pow, log_pow] at h
    norm_num at h
    apply (lt_div_iff₀ (log_pos (show 1 < r by linarith))).mpr
    linarith

/-- The exponent gap absorbs any fixed positive multiplier at all large radii. -/
theorem below_of_power {v : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (h : ∀ n : ℕ, log (v n : ℝ) ≤ C * power n) : Below v := by
  obtain ⟨r, hr, he, hb⟩ := benchmark
  refine ⟨r, 13 / 17, hr, he, by norm_num, by norm_num, hb, ?_⟩
  have hgap : 0 < 13 / 17 - a := by norm_num [a]
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (log C / (13 / 17 - a)))
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro n hn
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
  have hl := log_le_log (exp_pos _) (hN.le.trans hNn)
  rw [log_exp] at hl
  have h' := (div_le_iff₀ hgap).mp hl
  apply (h n).trans
  rw [power_pos (show 0 < n by omega), ← exp_log hC, ← exp_add, exp_le_exp]
  linarith

end SlowGrowth.Entropy
