import Exterior.Schedule
import Exterior.Blocks

/-! # Elementary second moments and tail bounds for the sampling clock -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Exterior

open LiouvilleProblem.Bank

variable {A : Type} [Fintype A] {R : ℕ}
  (P : Law A) (U : Type) [Fintype U] [Nonempty U] (hR : 2 ≤ R)

theorem count_mean (n : ℕ) :
    (mixed P U hR).E n (fun x => (countA x : ℝ)) = n * rate R := by
  induction n with
  | zero => simp [Law.zero]
  | succ n ih =>
    rw [count_rec P U hR n (fun i => (i : ℝ))]
    simp only [Nat.cast_add, Nat.cast_one, Law.add, Law.const, ih]
    ring

theorem count_second (n : ℕ) :
    (mixed P U hR).E n (fun x => (countA x : ℝ)^2) =
      (n * rate R)^2 + n * rate R * (1 - rate R) := by
  induction n with
  | zero => simp [Law.zero]
  | succ n ih =>
    rw [count_rec P U hR n (fun i => (i : ℝ)^2)]
    have h (i : ℕ) : ((i+1 : ℕ) : ℝ)^2 = (i : ℝ)^2 + 2*i + 1 := by push_cast; ring
    simp only [h, Law.add, Law.const, Law.mul, ih, count_mean]
    push_cast
    ring

include hR in
theorem count_scale (B : ℕ) : ((R*B : ℕ) : ℝ) * rate R = B := by
  have h : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  rw [rate, Nat.cast_mul]
  field_simp

theorem count_scaled (B : ℕ) :
    (mixed P U hR).E (R*B) (fun x => (countA x : ℝ)) = B := by
  rw [count_mean, count_scale hR]

theorem count_var (B : ℕ) :
    (mixed P U hR).E (R*B) (fun x => ((countA x : ℝ)-B)^2) ≤ B := by
  have h (i : ℕ) : ((i : ℝ)-B)^2 = (i : ℝ)^2 - (2*B)*i + (B : ℝ)^2 := by ring
  simp only [h, Law.add, mean_sub, Law.const, Law.mul, count_second, count_mean, count_scale hR]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (rate_pos hR).le]

theorem mean_square_bound {B : ℕ} (hB : 0 < B) (f : ℕ → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, B * f i ≤ c * ((i : ℝ) - B)^2) :
    (mixed P U hR).E (R*B) (fun x => f (countA x)) ≤ c := by
  have he := (mixed P U hR).mono (R*B)
    (f := fun x => B * f (countA x))
    (g := fun x => c * ((countA x : ℝ) - B)^2) (fun x _ => hf _)
  rw [Law.mul, Law.mul] at he
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hB : (0 : ℝ) < B)
  exact he.trans ((mul_le_mul_of_nonneg_left (count_var P U hR B) hc).trans_eq (mul_comm _ _))

theorem mean_excess {B : ℕ} (hB : 0 < B) :
    (mixed P U hR).E (R*B) (fun x => (excess B (countA x) : ℝ)) ≤ 1 := by
  apply mean_square_bound P U hR hB (fun i => (excess B i : ℝ)) zero_le_one
  intro i
  unfold excess
  rcases le_total i (2*B) with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, one_mul]
    exact sq_nonneg _
  rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
  linarith [sq_nonneg ((i : ℝ) - 3*B), sq_nonneg ((i : ℝ) - B)]

def heavy (B i : ℕ) : ℝ := bit (2*B < i) * i

theorem mean_heavy {B : ℕ} (hB : 0 < B) :
    (mixed P U hR).E (R*B) (fun x => heavy B (countA x)) ≤ 2 := by
  apply mean_square_bound P U hR hB (heavy B) (by norm_num)
  intro i
  by_cases hi : 2*B < i
  · simp only [heavy,bit,ite_eq_left hi,one_mul]
    have h : 2 * (B : ℝ) ≤ i := by exact_mod_cast hi.le
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2 * (i : ℝ) - B by linarith [Nat.cast_nonneg (α := ℝ) B])]
  simp only [heavy,bit,ite_eq_right hi,zero_mul,mul_zero]
  positivity

theorem overflow_prob {B : ℕ} (hB : 4 ≤ B) :
    (mixed P U hR).prob (R*B) (fun x => 2*B < countA x) ≤ 1/4 := by
  apply mean_square_bound P U hR (by omega : 0 < B) (fun i => bit (2*B < i)) (by norm_num)
  intro i
  by_cases hi : 2*B < i
  · simp only [bit,ite_eq_left hi,mul_one]
    have hb : (4 : ℝ) ≤ B := by exact_mod_cast hB
    have h : 2 * (B : ℝ) ≤ i := by exact_mod_cast hi.le
    nlinarith
  simp only [bit,ite_eq_right hi,mul_zero]
  positivity

theorem middle_prob {B : ℕ} (hB : 8 ≤ B) :
    1/2 ≤ (mixed P U hR).prob (R*B) (fun x => B ≤ 2*countA x ∧ countA x ≤ 2*B) := by
  have hp : (mixed P U hR).E (R*B)
      (fun x => 1 - bit (B ≤ 2*countA x ∧ countA x ≤ 2*B)) ≤ 1/2 := by
    apply mean_square_bound P U hR (by omega : 0 < B)
      (fun i => 1 - bit (B ≤ 2*i ∧ i ≤ 2*B)) (by norm_num)
    intro i
    by_cases hi : B ≤ 2*i ∧ i ≤ 2*B
    · simp only [bit,ite_eq_left hi,sub_self,mul_zero]
      positivity
    simp only [bit,ite_eq_right hi,sub_zero]
    have hb : (8 : ℝ) ≤ B := by exact_mod_cast hB
    push Not at hi
    by_cases hl : B ≤ 2*i
    · have h : 2 * (B : ℝ) < i := by exact_mod_cast hi hl
      nlinarith
    · have h : 2 * (i : ℝ) < B := by exact_mod_cast lt_of_not_ge hl
      nlinarith
  rw [mean_sub, Law.const] at hp
  unfold Law.prob
  linarith only [hp]

end LiouvilleProblem.Exterior
