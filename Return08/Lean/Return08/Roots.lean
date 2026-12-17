import Return08.Walk
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The return limsup and the unsquared estimate in the original question. -/

set_option autoImplicit false
noncomputable section
namespace Return08
open Filter
variable {G : Type} [Group G] {S : Finset G}

/-- The root limsup of the return probabilities. The value at time zero
has no effect on the filter at infinity. -/
def rootRate (S : Finset G) : ℝ :=
  Filter.limsup (fun n : ℕ => (returnProb S n) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- In the convolution, retain just the intermediate vertex 1. -/
private lemma return_repetitions (hm : Marking S) (n k : ℕ) :
    returnProb S n ^ k ≤ returnProb S (n * k) := by
  induction k with
  | zero => simp [return_zero]
  | succ k ih =>
    have hstep := term_le (walk_dot hm (n*k) n 1)
      (fun x => mul_nonneg (walk_nonneg hm _ _ x) (walk_nonneg hm _ _ x)) 1
    simp only [walk_diag] at hstep
    rw [pow_succ, Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_right ih (prob_interval hm n 1).1).trans hstep

private lemma root_le_iff (hm : Marking S) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    returnProb S n ^ ((n : ℝ)⁻¹) ≤ r ↔ returnProb S n ≤ r ^ n := by
  have hp : 0 ≤ returnProb S n := (prob_interval hm n 1).1
  rw [Real.rpow_inv_le_iff_of_pos hp hr (Nat.cast_pos.mpr hn), Real.rpow_natCast]

/-- Every eventual upper bound on the roots is an exponential bound at all
times, by repeating a fixed return long enough. This allows zero odd terms. -/
theorem rootRate_eq_spectralRadius (hm : Marking S) :
    rootRate S = spectralRadius S := by
  let f := fun n : ℕ => returnProb S n ^ ((n : ℝ)⁻¹)
  have hnonneg (n : ℕ) : 0 ≤ f n :=
    Real.rpow_nonneg (prob_interval hm n 1).1 _
  have hup : ∀ᶠ n in atTop, f n ≤ spectralRadius S :=
    (eventually_gt_atTop 0).mono fun n hn =>
      (root_le_iff hm (radius_pos hm).le hn).mpr ((radius_rate hm).2 n)
  have hlo := isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall hnonneg)
  refine le_antisymm (limsup_le_of_le hlo.isCoboundedUnder_le hup)
    (le_limsup_of_le (isBoundedUnder_of_eventually_le hup) ?_)
  intro r hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  have hr₀ := (hnonneg N).trans (hN N le_rfl)
  refine csInf_le (rates_valid hm).2 ⟨hr₀, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, return_zero]
  have hn₀ := Nat.pos_of_ne_zero hn
  have hlarge : N ≤ n * (N+1) :=
    (Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hn₀)
  have hbound := (root_le_iff hm hr₀ (Nat.mul_pos hn₀ (Nat.zero_lt_succ N))).mp
    (hN _ hlarge)
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero N) (pow_nonneg hr₀ n)
  rw [← pow_mul]
  exact (return_repetitions hm n (N+1)).trans hbound

/-- The limsup also agrees with the supremum over all positive times. -/
theorem rootRate_eq_sup (hm : Marking S) :
    rootRate S = sSup {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = returnProb S n ^ ((n : ℝ)⁻¹)} := by
  let A := {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = returnProb S n ^ ((n : ℝ)⁻¹)}
  have hu : ∀ x ∈ A, x ≤ spectralRadius S := by
    rintro x ⟨n, hn, rfl⟩
    exact (root_le_iff hm (radius_pos hm).le hn).mpr ((radius_rate hm).2 n)
  have hm' (n : ℕ) (hn : 0 < n) : returnProb S n ^ ((n : ℝ)⁻¹) ∈ A := ⟨n, hn, rfl⟩
  have hsup (n : ℕ) (hn : 0 < n) : returnProb S n ^ ((n : ℝ)⁻¹) ≤ sSup A :=
    le_csSup ⟨_, hu⟩ (hm' n hn)
  rw [rootRate_eq_spectralRadius hm]
  refine le_antisymm ?_ (csSup_le ⟨_, hm' 1 (by decide)⟩ hu)
  have hp : 0 ≤ sSup A :=
    (Real.rpow_nonneg (prob_interval hm 1 1).1 _).trans (hsup 1 (by decide))
  refine csInf_le (rates_valid hm).2 ⟨hp, ?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [return_zero]
  exact (root_le_iff hm hp (Nat.pos_of_ne_zero hn)).mp (hsup n (Nat.pos_of_ne_zero hn))

/-- Immediate reversal is the unique return after each possible first step. -/
lemma return_two (hm : Marking S) : returnProb S 2 = 1 / (S.card : ℝ) := by
  have hd := degree_pos hm
  have he (s : G) (hs : s ∈ S) : toIdentity S 1 (1 * s) = 1 / (S.card : ℝ) := by
    rw [one_mul, step_right]
    rw [Finset.sum_eq_single_of_mem (s⁻¹) (hm.2.2.1 s hs)]
    · simp [toIdentity]
    · intro t _ hne
      have hst : s*t ≠ 1 := by
        intro he
        exact hne (by calc
          t = s⁻¹*(s*t) := by simp
          _ = s⁻¹ := by rw [he, mul_one])
      simp [toIdentity, hst]
  unfold returnProb
  rw [step_right, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  field_simp

lemma unsquared_at (hm : Marking S) {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 0 < c) :
    (n : ℝ) ^ 3 * (returnProb S n) ^ 2 ≤ c ^ 2 * (spectralRadius S ^ n) ^ 2 ↔
      returnProb S n ≤ c * spectralRadius S ^ n * (n : ℝ) ^ (-(3/2 : ℝ)) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp : 0 ≤ returnProb S n := (prob_interval hm n 1).1
  have hr := pow_nonneg (radius_pos hm).le n
  have hpower := Real.rpow_pos_of_pos hn₀ (3/2)
  have hsq : ((n : ℝ) ^ (3/2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  rw [Real.rpow_neg hn₀.le, ← div_eq_mul_inv, le_div_iff₀ hpower,
    ← sq_le_sq₀ (mul_nonneg hp hpower.le) (mul_nonneg hc.le hr),
    mul_pow (returnProb S n), mul_pow c, hsq, mul_comm (returnProb S n ^ 2)]

/-- The two estimates differ by squaring their positive constants. -/
theorem returnBound_iff_rootRate (hm : Marking S) :
    ReturnBound S ↔ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      returnProb S n ≤ C * (rootRate S) ^ n * (n : ℝ) ^ (-(3/2 : ℝ)) := by
  simp only [rootRate_eq_spectralRadius hm]
  constructor
  · rintro ⟨K, hK, hb⟩
    refine ⟨Real.sqrt K, Real.sqrt_pos_of_pos hK, fun n hn => ?_⟩
    apply (unsquared_at hm hn (Real.sqrt_pos_of_pos hK)).mp
    rw [Real.sq_sqrt hK.le]
    exact hb n hn
  · rintro ⟨C, hC, hb⟩
    exact ⟨C^2, sq_pos_of_pos hC, fun n hn => (unsquared_at hm hn hC).mpr (hb n hn)⟩

end Return08
end
