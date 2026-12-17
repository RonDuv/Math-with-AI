import SlowGrowth.EntropyCount
import SlowGrowth.EntropyPower

/-!
From finite section encodings to the all-radius entropy bound and its conversion
to the strict upper exponent in `SlowGrowth.Below`.
-/
set_option autoImplicit false
open scoped Classical
open Finset Real

namespace SlowGrowth

namespace Entropy

variable {I : Type} [Fintype I] {v : ℕ → ℕ} {K : ℕ}

private theorem log_recurrence (hv : ∀ n, 0 < v n) (hK : 0 < K)
    {n : ℕ} (len : I → ℕ)
    (h : v n ≤ K * (n+1) ^ Fintype.card I * ∏ i, v (len i)) :
    log (v n : ℝ) ≤ log (K : ℝ) + (Fintype.card I : ℝ) * log ((n : ℝ) + 1) +
      ∑ i, log (v (len i) : ℝ) := by
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hv' (m : ℕ) : 0 < (v m : ℝ) := Nat.cast_pos.mpr (hv m)
  have hn : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hprod : 0 < ∏ i, (v (len i) : ℝ) := prod_pos fun _ _ => hv' _
  have hlog := log_le_log (hv' n) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_prod,
    log_mul (mul_pos hK' (pow_pos hn _)).ne' hprod.ne',
    log_mul hK'.ne' (pow_pos hn _).ne', log_pow, log_prod (fun i _ => (hv' (len i)).ne')] at hlog
  exact hlog

/-- An entropy recurrence with one admissible tuple for every sufficiently large n
gives a single power bound for the entire volume sequence. -/
theorem power_bound [Nonempty I] (hv₀ : v 0 = 1) (hv : ∀ n, 0 < v n) (hK : 0 < K)
    {ρ : ℝ} (hρ : 0 < ρ) (hslack : ρ ^ 16 * (Fintype.card I : ℝ) ^ 5 < 1)
    (hrec : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ len : I → ℕ,
      ((∑ i, len i : ℕ) : ℝ) ≤ ρ * n ∧
      v n ≤ K * (n+1) ^ Fintype.card I * ∏ i, v (len i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, log (v n : ℝ) ≤ C * power n := by
  obtain ⟨N, hrec⟩ := hrec
  let d : ℝ := Fintype.card I
  let δ := coeff ρ d
  have hd : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨hρ₁, hδ⟩ := slack hρ hd hslack
  let P := ∑ i ∈ range N, log (v i : ℝ)
  let D := (log (K : ℝ) + d * 2) / (1 - δ)
  let C := max 1 (max P D)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hPC : P ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hconst : log (K : ℝ) + d * 2 ≤ C * (1 - δ) :=
    (div_le_iff₀ (sub_pos.mpr hδ)).mp hDC
  refine ⟨C, hC, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, hv₀, power]
    have hn' := Nat.pos_of_ne_zero hn
    have hp := one_le_power hn'
    by_cases hN : N ≤ n
    · obtain ⟨len, hlen, hcount⟩ := hrec n hN
      have hlt (i : I) : len i < n := by
        have hs : ((∑ j, len j : ℕ) : ℝ) < n :=
          hlen.trans_lt (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hn') hρ₁)
        exact lt_of_le_of_lt
          (single_le_sum (f := len) (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.cast_lt.mp hs)
      have hsum : ∑ i, log (v (len i) : ℝ) ≤ C * (δ * power n) := by
        calc
          ∑ i, log (v (len i) : ℝ) ≤ ∑ i, C * power (len i) :=
            sum_le_sum fun i _ => ih (len i) (hlt i)
          _ ≤ _ := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_power hρ hn' len hlen) hC.le
      have hover : log (K : ℝ) + d * log ((n : ℝ) + 1) ≤ C * (1 - δ) * power n :=
        (overhead hn' hK (Fintype.card I)).trans
          (mul_le_mul_of_nonneg_right hconst (zero_le_one.trans hp))
      exact (log_recurrence hv hK len hcount).trans ((add_le_add hover hsum).trans_eq (by ring))
    · have hsmall : log (v n : ℝ) ≤ P :=
        single_le_sum (f := fun i => log (v i : ℝ))
          (fun i _ => log_nonneg (Nat.one_le_cast.mpr (hv i))) (mem_range.mpr (lt_of_not_ge hN))
      exact (hsmall.trans hPC).trans (le_mul_of_one_le_right hC.le hp)

end Entropy

/-- Section encodings on all sufficiently large balls imply the strict exponent
bound. A finite label distinguishes the possible first-level actions. -/
theorem below_of_sections {G I A : Type} [Group G] [Fintype I] [Nonempty I] [Fintype A]
    (S : Finset G) {ρ : ℝ} (hρ : 0 < ρ)
    (hslack : ρ ^ 16 * (Fintype.card I : ℝ) ^ 5 < 1)
    (hsec : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (head : ↥(ball S n) → A) (sec : ↥(ball S n) → I → G),
        Function.Injective (fun x => (head x, sec x)) ∧
        ∀ x, ∃ len : I → ℕ,
          ((∑ i, len i : ℕ) : ℝ) ≤ ρ * n ∧ ∀ i, sec x i ∈ ball S (len i)) :
    Below (volume S) := by
  obtain ⟨N, hsec⟩ := hsec
  have hv₀ : volume S 0 = 1 := by simp [volume, ball]
  have hA : 0 < Fintype.card A := by
    obtain ⟨head, _⟩ := hsec N le_rfl
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (ball S N).card from Entropy.vol_pos S N)
    exact Fintype.card_pos_iff.mpr ⟨head ⟨x, hx⟩⟩
  have hρ₁ := (Entropy.slack hρ (Nat.one_le_cast.mpr Fintype.card_pos) hslack).1
  have hcount (n : ℕ) (hn : N ≤ n) : ∃ len : I → ℕ,
      ((∑ i, len i : ℕ) : ℝ) ≤ ρ * n ∧
      volume S n ≤ Fintype.card A * (n+1) ^ Fintype.card I *
        ∏ i, volume S (len i) := by
    obtain ⟨head, sec, hinj, hb⟩ := hsec n hn
    exact Entropy.count S n hρ₁.le head sec hinj hb
  obtain ⟨C, hC, h⟩ := Entropy.power_bound hv₀ (Entropy.vol_pos S) hA hρ hslack ⟨N, hcount⟩
  exact Entropy.below_of_power hC h

end SlowGrowth
