import Problem

set_option autoImplicit false
open scoped Classical
namespace Return08
variable {G : Type} [Group G] {S : Finset G}

theorem return_zero (S : Finset G) : returnProb S 0 = 1 := by
  simp [returnProb, toIdentity]

theorem step_right (S : Finset G) (n : ℕ) (x : G) :
    toIdentity S (n+1) x =
      (∑ s ∈ S, toIdentity S n (x * s)) / (S.card : ℝ) := by
  rw [toIdentity]

theorem return_one (hm : Marking S) : returnProb S 1 = 0 := by
  have hs : ∀ s ∈ S, s ≠ 1 := by
    intro s h heq
    exact hm.2.1 (heq ▸ h)
  unfold returnProb
  rw [show (1 : ℕ) = 0 + 1 from rfl, step_right]
  have hz : (∑ s ∈ S, toIdentity S 0 (1 * s)) = 0 := by
    apply Finset.sum_eq_zero
    intro s h
    simp [toIdentity, hs s h]
  rw [hz, zero_div]

theorem prob_interval (hm : Marking S) (n : ℕ) (x : G) :
    0 ≤ toIdentity S n x ∧ toIdentity S n x ≤ 1 := by
  have hd : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hm.1)
  induction n generalizing x with
  | zero =>
    by_cases h : x = 1 <;> simp [toIdentity, h]
  | succ n ih =>
    rw [step_right]
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun s _ => (ih (x * s)).1)) hd.le
    · apply (div_le_iff₀ hd).mpr
      calc
        _ ≤ ∑ _s ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun s _ => (ih (x * s)).2)
        _ = 1 * (S.card : ℝ) := by simp

/-- The defining infimum is over a nonempty set bounded below. -/
theorem rates_valid (hm : Marking S) : (1 : ℝ) ∈ Rates S ∧ BddBelow (Rates S) := by
  refine ⟨⟨zero_le_one, ?_⟩, ⟨0, fun _ h => h.1⟩⟩
  intro n
  rw [one_pow]
  exact (prob_interval hm n 1).2

theorem radius_interval (hm : Marking S) :
    0 ≤ spectralRadius S ∧ spectralRadius S ≤ 1 := by
  obtain ⟨h, hb⟩ := rates_valid hm
  unfold spectralRadius
  exact ⟨le_csInf (show (Rates S).Nonempty from ⟨1, h⟩) (fun _ hx => hx.1),
    csInf_le hb h⟩

def Counterexample (T : Finset G) : Prop :=
  Marking T ∧ spectralRadius T < 1 ∧
    ∀ C : ℝ, 0 < C → ∃ n : ℕ, 1 ≤ n ∧
      C * (spectralRadius T ^ n) ^ 2 < (n : ℝ) ^ 3 * (returnProb T n) ^ 2

theorem negative_iff : (¬ Question) ↔
    ∃ (H : Type) (h : Group H) (T : Finset H), @Counterexample H h T := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    intro H h T hm hr
    apply Classical.byContradiction
    intro bad
    apply none
    refine ⟨H, h, T, hm, hr, ?_⟩
    intro C hc
    apply Classical.byContradiction
    intro fails
    apply bad
    refine ⟨C, hc, ?_⟩
    intro n hn
    exact le_of_not_gt (fun hgt => fails ⟨n, hn, hgt⟩)
  · intro witness yes
    obtain ⟨H, h, T, hm, hr, hfail⟩ := witness
    obtain ⟨C, hc, hbound⟩ := @yes H h T hm hr
    obtain ⟨n, hn, hgt⟩ := hfail C hc
    exact (not_lt_of_ge (hbound n hn)) hgt

end Return08
