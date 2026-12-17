import Occupation10.Walk

/-! The dyadic argument with arbitrary geometric ratio K. -/
set_option autoImplicit false
noncomputable section

namespace Occupation10.Heat
variable {D K M u v d : ℝ}

def band (D K M u : ℝ) (j : ℕ) := D^(j+1) * min u (2*M / K^j)
def potential (D K M u : ℝ) := ∑' j, band D K M u j

theorem band_nonneg (hD : 0 < D) (hK : D < K) (hM : 0 ≤ M) (hu : 0 ≤ u) (j : ℕ) :
    0 ≤ band D K M u j := by
  have := hD.trans hK
  exact mul_nonneg (by positivity) (le_min hu (by positivity))

theorem potential_estimate (hD : 0 < D) (hK : D < K) (hM : 0 ≤ M) (hu : 0 ≤ u) :
    Summable (band D K M u) ∧ potential D K M u ≤ 2*D*M*(1-D/K)⁻¹ := by
  have hK' := hD.trans hK
  have hq := (div_lt_one hK').mpr hK
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ D/K) hq
  have hb (j : ℕ) : band D K M u j ≤ 2*D*M*(D/K)^j := by
    unfold band
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ D^(j+1))).trans ?_
    rw [pow_succ, div_pow]
    exact le_of_eq (by ring)
  have hs := Summable.of_nonneg_of_le (band_nonneg hD hK hM hu) hb (hg.mul_left _)
  refine ⟨hs, (hs.tsum_le_tsum hb (hg.mul_left _)).trans ?_⟩
  rw [hg.tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq]

/-- The single band containing u accounts for at least the needed drop. -/
theorem potential_drop (hD : 0 < D) (hK : D < K) (hM : 0 ≤ M)
    (hv : 0 ≤ v) (hvu : v ≤ u) {j : ℕ} (hj : u ≤ 2*M / K^j) :
    D^(j+1) * (u-v) ≤ potential D K M u - potential D K M v := by
  have hs := (potential_estimate hD hK hM (hv.trans hvu)).1
  have hs' := (potential_estimate hD hK hM hv).1
  have hb (i : ℕ) : 0 ≤ band D K M u i - band D K M v i :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (min_le_min_right _ hvu) (by positivity))
  unfold potential
  rw [← hs.tsum_sub hs']
  refine le_trans ?_ ((hs.sub hs').le_tsum j (fun i _ => hb i))
  simp only [band, min_eq_left hj, min_eq_left (hvu.trans hj), mul_sub, le_refl]

theorem sequence_sum (hD : 0 < D) (hK : D < K) (hM : 0 ≤ M) (hd : 0 < d) {u : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hdec : ∀ n, u (n+1) ≤ u n)
    (hlevel : ∀ n, 0 < u n → ∃ j : ℕ,
      u n ≤ 2*M / K^j ∧ d*u n ≤ D^(j+1)*(u n-u (n+1))) :
    Summable u ∧ (∑' n, u n) ≤ 2*D*M*(1-D/K)⁻¹ / d := by
  let A (n : ℕ) := potential D K M (u n)
  have hdrop (n : ℕ) : d*u n ≤ A n - A (n+1) := by
    by_cases h : 0 < u n
    · obtain ⟨j, hj, he⟩ := hlevel n h
      exact he.trans (potential_drop hD hK hM (hu _) (hdec n) hj)
    have he := le_antisymm (hdec n) ((le_of_not_gt h).trans (hu _))
    dsimp only [A]
    rw [he, sub_self, le_antisymm (le_of_not_gt h) (hu _), mul_zero]
  have hsum (N : ℕ) : d * (∑ n ∈ Finset.range N, u n) ≤ A 0 - A N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith only [ih, hdrop N]
  have bound (N : ℕ) : (∑ n ∈ Finset.range N, u n) ≤ 2*D*M*(1-D/K)⁻¹ / d := by
    rw [le_div_iff₀ hd, mul_comm]
    have ha : 0 ≤ A N := tsum_nonneg (band_nonneg hD hK hM (hu N))
    exact (hsum N).trans ((sub_le_self _ ha).trans (potential_estimate hD hK hM (hu 0)).2)
  have hs := summable_of_sum_range_le hu bound
  exact ⟨hs, hs.tsum_le_of_sum_range_le bound⟩

end Occupation10.Heat
