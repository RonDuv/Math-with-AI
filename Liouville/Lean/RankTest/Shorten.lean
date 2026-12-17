import RankTest.Words

/-! Recover the pivot-probability criterion by shortening a finite test. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.RankTest

def Test.trunc (t : Test) (m : ℕ) (h : 0 < m) : Test := {t with L := m, posL := h}

private lemma divide (S k : ℕ) (hk : 0 < k) (h : 8*k ≤ S) :
    ∃ m : ℕ, 0 < m ∧ m ≤ S ∧ 2*k*(m+1) ≤ S ∧ S ≤ 8*k*m := by
  let m := S / (4*k)
  have h1 : 4*k*m ≤ S := Nat.mul_div_le S _
  have h2 : S < 4*k*(m+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*k)).mp (Nat.lt_succ_self _)
  have h3 : 8*k ≤ 4*k*m + 4*k := by
    rw [mul_add, mul_one] at h2
    omega
  have hm : 0 < m := by
    by_contra! hc
    simp [Nat.eq_zero_of_le_zero hc] at h3
    omega
  refine ⟨m, hm, Nat.div_le_self _ _, ?_, ?_⟩
  · rw [mul_add, mul_one]
    linarith
  · rw [mul_add, mul_one] at h2
    linarith

theorem shorten (t : Test) {ε : ℝ} (he : 0 < ε) (k : ℕ) (hk : 0 < k)
    (h : 8*k ≤ t.L) (hQ : t.L ≤ (k : ℝ) * rank t.Q t.g t.v t.L)
    (hP : 16 * (k : ℝ)^2 * t.r ≤ ε * t.L) :
    ∃ t' : Test, 0 < t'.p ∧ t'.r ≤ ε * t'.L * t'.p := by
  obtain ⟨m, hm, hms, h1, h2⟩ := divide _ _ hk h
  have h1' : 2 * (k : ℝ) * (m+1 : ℝ) ≤ t.L := by exact_mod_cast h1
  have h2' : (t.L : ℝ) ≤ 8 * (k : ℝ) * m := by exact_mod_cast h2
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs : 0 < (t.L : ℝ) := by exact_mod_cast t.posL
  let p := pivot t.Q t.g t.v m
  have hQ' : 1 ≤ 2 * (k : ℝ) * p := by
    have hb := slope t.Q t.g t.v (fun a => (t.posQ a).le) t.normQ hms
    have hc := hQ.trans (mul_le_mul_of_nonneg_left hb hk'.le)
    apply le_of_mul_le_mul_left _ hs
    dsimp only [p]
    linarith only [h1', hc]
  have hp : 0 < p := pos_of_mul_pos_right (zero_lt_one.trans_le hQ') (by positivity)
  refine ⟨t.trunc m hm, hp, ?_⟩
  change rank t.P t.g t.v m ≤ ε * (m : ℝ) * p
  have hmono := rank_mono t.P t.g t.v (fun a => (t.posP a).le) t.normP hms
  apply hmono.trans
  apply le_of_mul_le_mul_left _ (show 0 < 16 * (k : ℝ)^2 by positivity)
  calc
    _ ≤ ε * t.L := hP
    _ ≤ ε * (8 * (k : ℝ) * m) := mul_le_mul_of_nonneg_left h2' he.le
    _ ≤ ε * (8 * (k : ℝ) * m) * (2 * (k : ℝ) * p) :=
      le_mul_of_one_le_right (by positivity) hQ'
    _ = _ := by ring

end LiouvilleProblem.RankTest
