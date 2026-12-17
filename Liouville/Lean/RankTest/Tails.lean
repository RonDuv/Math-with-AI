import RankTest.Parity

/-! A two-sided detector from exponential moments and the tag collision estimate. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Bank

variable (N : ℕ) (k : Type) [Fintype k] [Nonempty k]

theorem exp_step (b : Bool) (n : ℕ) :
    (law N k b).E n (fun l => (2 : ℝ) ^ tilt b (l.map step).sum) = (9/10 : ℝ)^n := by
  induction n with
  | zero => simp [Law.zero, tilt]
  | succ n ih =>
    rw [Law.cons]
    have ht (x y : ℤ) : tilt b (x+y) = tilt b x + tilt b y := by
      cases b <;> simp [tilt, add_comm]
    simp only [List.map_cons, List.sum_cons, ht, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    simp_rw [Law.mul, ih]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, mgf, pow_succ']

theorem neg_pass (n : ℕ) :
    (law N k false).prob n (fun l => (N : ℤ) ≤ (l.map step).sum) ≤ ((2:ℝ)^N)⁻¹ := by
  let P := law N k false
  have h : P.E n (fun l => bit ((N : ℤ) ≤ (l.map step).sum)) ≤
      P.E n (fun l => ((2:ℝ)^N)⁻¹ * (2 : ℝ) ^ tilt false (l.map step).sum) := by
    apply P.mono
    intro l _
    unfold bit
    split
    next h =>
      rw [one_le_inv_mul₀ (by positivity : 0 < (2:ℝ)^N)]
      change (2:ℝ)^N ≤ (2:ℝ) ^ (l.map step).sum
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) h
    · exact mul_nonneg (by positivity) (zpow_pos (by norm_num : (0:ℝ) < 2) _).le
  refine h.trans ?_
  rw [Law.mul, exp_step]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))


theorem pos_fail (n : ℕ) (hn : 16*N ≤ n) :
    (law N k true).prob n (fun l => ¬ (N : ℤ) ≤ (l.map step).sum) ≤ ((2:ℝ)^N)⁻¹ := by
  let P := law N k true
  have h : P.E n (fun l => bit (¬ (N : ℤ) ≤ (l.map step).sum)) ≤
      P.E n (fun l => (2:ℝ)^N * (2 : ℝ) ^ tilt true (l.map step).sum) := by
    apply P.mono
    intro l _
    unfold bit
    split
    next h =>
      change 1 ≤ (2:ℝ)^N * (2:ℝ) ^ (-(l.map step).sum)
      rw [zpow_neg, mul_comm, one_le_inv_mul₀ (zpow_pos (by norm_num) _ : 0 < (2:ℝ) ^ (l.map step).sum),
        ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (le_of_not_ge h)
    · exact mul_nonneg (by positivity) (zpow_pos (by norm_num : (0:ℝ) < 2) _).le
  refine h.trans ?_
  rw [Law.mul, exp_step]
  calc
    _ ≤ (2:ℝ)^N * (9/10)^(16*N) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
        (by positivity)
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

def err (N n : ℕ) : ℝ := ((n : ℝ)^2 + 1) * ((2 : ℝ)^N)⁻¹

theorem low_tail (n : ℕ) :
    (law N k false).prob n (fun l => passes (parity l)) ≤ err N n := by
  apply le_trans ((law N k false).union n (q := fun l => ¬ (l.map tag).Nodup)
    (r := fun l => (N : ℤ) ≤ (l.map step).sum) ?_)
  · simpa [err, add_mul] using add_le_add (collision_bound N k false n) (neg_pass N k n)
  · intro l _ h
    by_cases hx : (l.map tag).Nodup
    · right
      rwa [← score_eq l hx]
    · exact Or.inl hx

theorem high_tail (n : ℕ) (hn : 16*N ≤ n) :
    (law N k true).prob n (fun l => ¬ passes (parity l)) ≤ err N n := by
  apply le_trans ((law N k true).union n (q := fun l => ¬ (l.map tag).Nodup)
    (r := fun l => ¬ (N : ℤ) ≤ (l.map step).sum) ?_)
  · simpa [err, add_mul] using add_le_add (collision_bound N k true n) (pos_fail N k n hn)
  · intro l _ h
    by_cases hx : (l.map tag).Nodup
    · right
      rwa [← score_eq l hx]
    · exact Or.inl hx

end LiouvilleProblem.Bank
