import Boundary.Variance

/-!
# Optimal prediction of a walk's starting point

Give the starting points `a` and `b` equal prior weight and labels +1 and −1.
The score is the conditional mean of the label given the endpoint. Completing
the square identifies its advantage over every competing statistic.
-/

open scoped BigOperators
open Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Posterior
open Bank Boundary

variable {A G : Type} [Fintype A] [Group G] (P : Law A) (s : A → G) (a b : G)

def transition (n : ℕ) (x z : G) : ℝ :=
  mass P (fun l => x * endpoint s l) n z

/-- The convention for division by zero gives score zero at unreachable endpoints. -/
def score (n : ℕ) (z : G) : ℝ :=
  (transition P s n a z - transition P s n b z) /
    (transition P s n a z + transition P s n b z)

def value (n : ℕ) : ℝ :=
  walk P s n (score P s a b n) a - walk P s n (score P s a b n) b

def objective (n : ℕ) (f : G → ℝ) : ℝ :=
  2 * (walk P s n f a - walk P s n f b) -
    walk P s n (fun z => f z ^ 2) a - walk P s n (fun z => f z ^ 2) b

theorem score_bound (n : ℕ) (z : G) : |score P s a b n z| ≤ 1 := by
  have ha : 0 ≤ transition P s n a z := mass_nonneg _ _ _ _
  have hb : 0 ≤ transition P s n b z := mass_nonneg _ _ _ _
  unfold score
  rcases (add_nonneg ha hb).eq_or_lt with hz | hpos
  · simp [← hz]
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem complete_square {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (u : ℝ) :
    let r := (p - q) / (p + q)
    2 * (p * u - q * u) - p * u ^ 2 - q * u ^ 2 +
      p * (r - u) ^ 2 + q * (r - u) ^ 2 = p * r - q * r := by
  intro r
  have he : (p + q) * r = p - q := by
    by_cases hz : p + q = 0
    · rw [hz, zero_mul]
      linarith
    rw [mul_comm]
    exact div_mul_cancel₀ _ hz
  linear_combination (r - 2 * u) * he

theorem optimal (n : ℕ) (f : G → ℝ) :
    objective P s a b n f +
      walk P s n (fun z => (score P s a b n z - f z) ^ 2) a +
      walk P s n (fun z => (score P s a b n z - f z) ^ 2) b =
      value P s a b n := by
  classical
  let U := outcomes (fun l => a * endpoint s l) n ∪ outcomes (fun l => b * endpoint s l) n
  have ha (g : G → ℝ) : walk P s n g a = ∑ z ∈ U, transition P s n a z * g z :=
    (sum_mass_eq P (fun l => a * endpoint s l) n (s := U) subset_union_left g).symm
  have hb (g : G → ℝ) : walk P s n g b = ∑ z ∈ U, transition P s n b z * g z :=
    (sum_mass_eq P (fun l => b * endpoint s l) n (s := U) subset_union_right g).symm
  simp only [objective, value, ha, hb, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  exact complete_square (mass_nonneg P (fun l => a * endpoint s l) n z)
    (mass_nonneg P (fun l => b * endpoint s l) n z) (f z)

/-- A bounded harmonic function distinguishing the two starts gives a
uniform positive advantage, by using a fixed small multiple as predictor. -/
theorem separated {h : G → ℝ} {C : ℝ} (hb : ∀ z, |h z| ≤ C)
    (hh : Harmonic P s h) (hne : h a ≠ h b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n, ε ≤ value P s a b n := by
  let t := (h a - h b) / (2 * (C ^ 2 + 1))
  have hd : 0 < 2 * (C ^ 2 + 1) := by positivity
  have ht : t * (2 * (C ^ 2 + 1)) = h a - h b := div_mul_cancel₀ _ hd.ne'
  have ht0 : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hd.ne'
  refine ⟨2 * t ^ 2, mul_pos (by norm_num) (sq_pos_of_ne_zero ht0), ?_⟩
  intro n
  have he (x : G) : walk P s n (fun z => t * h z) x = t * h x := by
    calc
      _ = t * walk P s n h x := P.mul n t (fun l => h (x * endpoint s l))
      _ = _ := by rw [walk_harmonic P s hh]
  have hs (x : G) : walk P s n (fun z => (t * h z) ^ 2) x ≤ t ^ 2 * C ^ 2 := by
    unfold walk
    apply P.le
    intro l _
    simp only [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hb _).trans (le_abs_self C))) (sq_nonneg t)
  have hn (x : G) : 0 ≤ walk P s n (fun z => (score P s a b n z - t * h z) ^ 2) x := by
    unfold walk
    rw [← P.const n 0]
    exact P.mono n fun _ _ => sq_nonneg _
  rw [← optimal P s a b n (fun z => t * h z), objective, he, he]
  calc
    _ ≤ 2 * (t * h a - t * h b) - t ^ 2 * C ^ 2 - t ^ 2 * C ^ 2 := by
      rw [← mul_sub, ← ht]
      linarith only [sq_nonneg t, sq_nonneg (t * C)]
    _ ≤ _ := by linarith only [hs a, hs b, hn a, hn b]

end LiouvilleProblem.Posterior
