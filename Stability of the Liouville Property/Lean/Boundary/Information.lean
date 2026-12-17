import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing two finite laws

All logarithms in the Lean proof are natural. The likelihood ratio inequalities
here will compare the endpoint law given the first letter with the full law.
The ambient type of endpoints can be arbitrary.
-/

open scoped BigOperators Real
open Finset Real
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary

private theorem sqrt_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ x * (log x - log y) - x + y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [sq_sqrt hy]
  have hy' := h hx
  have hxp := sqrt_pos.2 hx
  have hyp := sqrt_pos.2 hy'
  have ht := log_le_sub_one_of_pos (div_pos hyp hxp)
  rw [log_div hyp.ne' hxp.ne', log_sqrt hy, log_sqrt hx.le] at ht
  have hu := mul_le_mul_of_nonneg_left ht hx.le
  rw [mul_sub, mul_sub, mul_one, show x * (√y / √x) = √x * √y by
    field_simp
    rw [sq_sqrt hx.le]] at hu
  nlinarith [sq_sqrt hx.le, sq_sqrt hy]

private theorem mul_log_le {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : a*x ≤ y) :
    a * (x * (log x - log y)) ≤ |x-y| := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hy := lt_of_lt_of_le (mul_pos ha hx) h
  have ht := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne', div_sub_one hy.ne'] at ht
  rw [← mul_assoc]
  calc
    _ ≤ a*x * ((x-y)/y) := mul_le_mul_of_nonneg_left ht (mul_pos ha hx).le
    _ ≤ y * (|x-y|/y) := by
      exact (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (le_abs_self _) hy.le) (mul_pos ha hx).le).trans
          (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := mul_div_cancel₀ _ hy.ne'

variable {X : Type} {t : Finset X} {p q : X → ℝ}

def divergence (t : Finset X) (p q : X → ℝ) : ℝ :=
  ∑ x ∈ t, p x * (log (p x) - log (q x))

theorem hellinger_le_divergence (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h : ∀ x, 0 < p x → 0 < q x) (ht : ∑ x ∈ t, p x = 1)
    (hu : ∑ x ∈ t, q x = 1) :
    ∑ x ∈ t, (√(p x) - √(q x))^2 ≤ divergence t p q := by
  have hl := sum_le_sum (s := t) fun x _ => sqrt_log_le (hp x) (hq x) (h x)
  rwa [sum_add_distrib, sum_sub_distrib, ht, hu, sub_add_cancel] at hl

theorem divergence_nonneg (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h : ∀ x, 0 < p x → 0 < q x) (ht : ∑ x ∈ t, p x = 1)
    (hu : ∑ x ∈ t, q x = 1) : 0 ≤ divergence t p q :=
  (sum_nonneg fun _ _ => sq_nonneg _).trans (hellinger_le_divergence hp hq h ht hu)

/-- A bounded statistic whose means differ certifies positive divergence. -/
theorem divergence_lower (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h : ∀ x, 0 < p x → 0 < q x) (ht : ∑ x ∈ t, p x = 1)
    (hu : ∑ x ∈ t, q x = 1) {f : X → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    ((∑ x ∈ t, p x * f x) - ∑ x ∈ t, q x * f x)^2 ≤
      divergence t p q * (4 * C^2) := by
  let r (x : X) := √(p x) - √(q x)
  let s (x : X) := (√(p x) + √(q x)) * f x
  have he (x : X) : p x * f x - q x * f x = r x * s x := by
    unfold r s
    rw [← sub_mul, ← mul_assoc, mul_comm (√(p x) - √(q x)), ← sq_sub_sq, sq_sqrt (hp x), sq_sqrt (hq x)]
  have hs (x : X) : s x ^ 2 ≤ 2 * (p x + q x) * C^2 := by
    unfold s
    rw [mul_pow]
    apply mul_le_mul _ _ (sq_nonneg _) (by have := hp x; have := hq x; positivity)
    · nlinarith [sq_sqrt (hp x), sq_sqrt (hq x), sq_nonneg (√(p x) - √(q x))]
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) (hf x) 2
  have hs' : ∑ x ∈ t, s x ^ 2 ≤ 4 * C^2 := by
    refine (sum_le_sum fun x _ => hs x).trans ?_
    rw [← sum_mul, ← mul_sum, sum_add_distrib, ht, hu]
    norm_num
  rw [← sum_sub_distrib]
  simp_rw [he]
  exact (sum_mul_sq_le_sq_mul_sq t r s).trans (mul_le_mul
    (hellinger_le_divergence hp hq h ht hu) hs' (sum_nonneg fun _ _ => sq_nonneg _)
    (divergence_nonneg hp hq h ht hu))

/-- For a mixture of weight `a`, a single bounded statistic witnesses at
least `a` times the divergence. -/
theorem divergence_upper (hp : ∀ x, 0 ≤ p x) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, a * p x ≤ q x) (t : Finset X) :
    ∃ f : X → ℝ, (∀ x, |f x| ≤ 1) ∧
      a * divergence t p q ≤ (∑ x ∈ t, p x * f x) - ∑ x ∈ t, q x * f x := by
  refine ⟨fun x => if q x ≤ p x then 1 else -1, ?_, ?_⟩
  · intro x
    dsimp
    split <;> simp
  rw [divergence, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => (mul_log_le ha (hp x) (h x)).trans ?_
  dsimp
  split
  next h => simp [abs_of_nonneg (sub_nonneg.2 h)]
  next h => simp [abs_of_neg (sub_neg.2 (lt_of_not_ge h))]

end LiouvilleProblem.Boundary
