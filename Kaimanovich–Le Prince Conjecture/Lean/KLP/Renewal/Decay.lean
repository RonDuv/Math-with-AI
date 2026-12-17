import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The decay estimate in rank six

Throughout the counterexample the rank is six. Summability of the power 6/4
and stability of its bound under convolution allow the same induction constant
at every time.
-/

set_option autoImplicit false
open Finset
noncomputable section
namespace KLP.Renewal

def decay (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(3/2 : ℝ))

@[simp] theorem decay_zero : decay 0 = 1 := by simp [decay]

theorem decay_pos (n : ℕ) : 0 < decay n := by
  unfold decay
  positivity

theorem decay_nonneg (n : ℕ) : 0 ≤ decay n := (decay_pos n).le

theorem decay_anti : Antitone decay := by
  intro m n h
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) 1) (by norm_num)

theorem decay_le_one (n : ℕ) : decay n ≤ 1 := by
  simpa using decay_anti (Nat.zero_le n)

theorem summable_decay : Summable decay := by
  have h := Real.summable_nat_rpow.mpr (show -(3/2 : ℝ) < -1 by norm_num)
  unfold decay
  simpa using (summable_nat_add_iff 1).mpr h

def mass : ℝ := ∑' n : ℕ, decay n

theorem sum_decay_le (s : Finset ℕ) : ∑ n ∈ s, decay n ≤ mass :=
  summable_decay.sum_le_tsum s (fun n _ => decay_nonneg n)

theorem one_le_mass : 1 ≤ mass := by simpa using sum_decay_le {0}

theorem mass_pos : 0 < mass := lt_of_lt_of_le zero_lt_one one_le_mass

theorem decay_compare {m n : ℕ} (h : n ≤ 2*m+1) : decay m ≤ 4 * decay n := by
  have hx : 0 < (m : ℝ) + 1 := by positivity
  have hy : 0 < (n : ℝ) + 1 := by positivity
  have hxy : ((n : ℝ) + 1) / 2 ≤ (m : ℝ) + 1 := by
    have hh : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast h
    linarith
  calc
    decay m ≤ (((n : ℝ) + 1) / 2) ^ (-(3/2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by norm_num)
    _ = (2 : ℝ) ^ (3/2 : ℝ) * decay n := by
      rw [Real.div_rpow hy.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
      rfl
    _ ≤ 4 * decay n := by
      apply mul_le_mul_of_nonneg_right _ (decay_nonneg n)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (3:ℝ)/2 ≤ 2)).trans (by norm_num)

theorem decay_shift (m l : ℕ) : decay m ≤ ((l : ℝ) + 1)^2 * decay (m+l) := by
  have h := Real.rpow_le_rpow_of_nonpos
    (by positivity : (0 : ℝ) < (↑(m+l : ℕ) + 1) / ((l:ℝ)+1))
    (show ((↑(m+l : ℕ) : ℝ) + 1) / ((l:ℝ)+1) ≤ (m:ℝ)+1 by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) l)])
    (show -(3/2 : ℝ) ≤ 0 by norm_num)
  rw [Real.div_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity : (0:ℝ) ≤ (l:ℝ) + 1), div_inv_eq_mul, mul_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (decay_nonneg (m+l)))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num)

theorem decay_pair {i j n : ℕ} (h : i+j=n) :
    decay i * decay j ≤ 4 * decay n * (decay i + decay j) := by
  rcases le_total i j with hij | hij
  · rw [mul_comm (decay i)]
    exact mul_le_mul (decay_compare (by omega : n ≤ 2*j+1))
      (le_add_of_nonneg_right (decay_nonneg j)) (decay_nonneg i)
      (mul_nonneg (by norm_num) (decay_nonneg n))
  · exact mul_le_mul (decay_compare (by omega : n ≤ 2*i+1))
      (le_add_of_nonneg_left (decay_nonneg i)) (decay_nonneg j)
      (mul_nonneg (by norm_num) (decay_nonneg n))

theorem sum_antidiagonal_right_le (n : ℕ) :
    ∑ p ∈ antidiagonal n, decay p.2 ≤ mass := by
  rw [← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_decay_le _

theorem sum_antidiagonal_left_le (n : ℕ) :
    ∑ p ∈ antidiagonal n, decay p.1 ≤ mass := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_decay_le _

theorem convolution_le (n : ℕ) :
    ∑ p ∈ antidiagonal n, decay p.1 * decay p.2 ≤ (8 * mass) * decay n := by
  calc
    _ ≤ ∑ p ∈ antidiagonal n, 4 * decay n * (decay p.1 + decay p.2) :=
      sum_le_sum fun _ hp => decay_pair (mem_antidiagonal.mp hp)
    _ ≤ 4 * decay n * (mass + mass) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (sum_antidiagonal_left_le n) (sum_antidiagonal_right_le n))
        (mul_nonneg (by norm_num) (decay_nonneg n))
    _ = _ := by ring

end KLP.Renewal
