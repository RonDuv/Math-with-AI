import Exterior.Stream
import RankTest.Probability

/-! # Independent insertion of uniform sampling steps -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Exterior

open LiouvilleProblem.Bank

variable {A : Type} [Fintype A] {R : ℕ}

theorem snoc (P : Law A) (n : ℕ) (f : List A → ℝ) :
    P.E (n+1) f = P.E n (fun x => ∑ a, P.val a * f (x ++ [a])) := by
  rw [P.split]
  apply P.congr
  intro x _
  rw [P.cons]
  simp only [P.zero]

theorem mean_sub (P : Law A) (n : ℕ) (f g : List A → ℝ) :
    P.E n (fun x => f x - g x) = P.E n f - P.E n g := by
  simp only [Law.E, RankTest.avg, mul_sub, Finset.sum_sub_distrib]

theorem mean_nonneg (P : Law A) (n : ℕ) {f : List A → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E n f :=
  (P.const n 0).symm.trans_le (P.mono n (fun x _ => h x))

def rate (R : ℕ) : ℝ := (R : ℝ)⁻¹

theorem rate_pos (hR : 2 ≤ R) : 0 < rate R := by
  have : 0 < R := by omega
  unfold rate
  positivity

theorem rate_le (hR : 2 ≤ R) : rate R ≤ 1/2 := by
  have h : (2 : ℝ) ≤ R := by exact_mod_cast hR
  rw [rate, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

variable (P : Law A) (U : Type) [Fintype U] [Nonempty U]

def fee (R : ℕ) (U : Type) [Fintype U] : ℝ := (1 - rate R) / Fintype.card U

theorem fee_pos (hR : 2 ≤ R) : 0 < fee R U := by
  have : 0 < 1 - rate R := by linarith [rate_le hR]
  exact div_pos this (by exact_mod_cast Fintype.card_pos)

theorem fee_sum (R : ℕ) : (∑ _ : U, fee R U) = 1 - rate R := by
  have h : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [fee]
  field_simp

/-- With probability 1/R take an ordinary letter, otherwise draw a uniform sample. -/
def mixed (hR : 2 ≤ R) : Law (A ⊕ U) where
  val := Sum.elim (fun a => rate R * P.val a) (fun _ => fee R U)
  nonneg := by
    rintro (a|u)
    · exact mul_nonneg (rate_pos hR).le (P.nonneg a)
    · exact (fee_pos U hR).le
  norm := by
    rw [Fintype.sum_sum_type]
    change (∑ a, rate R * P.val a) + (∑ _ : U, fee R U) = 1
    rw [← Finset.mul_sum, P.norm, mul_one, fee_sum]
    ring

variable (hR : 2 ≤ R)

@[simp] theorem mixed_left (a : A) :
    (mixed P U hR).val (.inl a) = rate R * P.val a := rfl

@[simp] theorem mixed_right (u : U) :
    (mixed P U hR).val (.inr u) = fee R U := rfl

theorem mixed_pos (hp : ∀ a, 0 < P.val a) (s : A ⊕ U) : 0 < (mixed P U hR).val s := by
  rcases s with a|u
  · exact mul_pos (rate_pos hR) (hp a)
  · exact fee_pos U hR

theorem mixed_rat (hp : ∀ a, ∃ r : ℚ, (r : ℝ) = P.val a) (s : A ⊕ U) :
    ∃ r : ℚ, (r : ℝ) = (mixed P U hR).val s := by
  rcases s with a|u
  · obtain ⟨r,hr⟩ := hp a
    refine ⟨(R : ℚ)⁻¹ * r,?_⟩
    simp [rate,hr]
  · refine ⟨(1 - (R : ℚ)⁻¹) / Fintype.card U,?_⟩
    simp [fee,rate]

theorem mixed_le (Q : Law A) (hp : ∀ a, P.val a ≤ 4 * Q.val a) (s : A ⊕ U) :
    (mixed P U hR).val s ≤ 4 * (mixed Q U hR).val s := by
  rcases s with a|u
  · rw [mixed_left, mixed_left, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hp a) (rate_pos hR).le
  · simp only [mixed_right]
    linarith [fee_pos U hR]

theorem count_rec (n : ℕ) (f : ℕ → ℝ) :
    (mixed P U hR).E (n+1) (fun x => f (countA x)) =
      rate R * (mixed P U hR).E n (fun x => f (countA x+1)) +
      (1-rate R) * (mixed P U hR).E n (fun x => f (countA x)) := by
  rw [Law.cons, Fintype.sum_sum_type]
  simp only [mixed_left, mixed_right, count_left, count_right]
  rw [← Finset.sum_mul, ← Finset.mul_sum, P.norm, mul_one, ← Finset.sum_mul, fee_sum]

theorem active_rec (n : ℕ) (f : List A → ℝ) :
    (mixed P U hR).E (n+1) (fun x => f (active x)) =
      rate R * (∑ a, P.val a * (mixed P U hR).E n (fun x => f (a::active x))) +
      (1-rate R) * (mixed P U hR).E n (fun x => f (active x)) := by
  rw [Law.cons, Fintype.sum_sum_type]
  simp only [mixed_left, mixed_right, active_left, active_right, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_mul, fee_sum]

/-- Conditional on its length, the ordinary subword has the original product law. -/
theorem active_law (n : ℕ) (f : List A → ℝ) :
    (mixed P U hR).E n (fun x => f (active x)) =
      (mixed P U hR).E n (fun x => P.E (countA x) f) := by
  induction n generalizing f with
  | zero => simp [Law.zero]
  | succ n ih =>
    rw [active_rec, count_rec P U hR n (fun i => P.E i f), ih f]
    have he (x : List (A ⊕ U)) :
        P.E (countA x + 1) f =
          ∑ a, P.val a * P.E (countA x) (fun l => f (a::l)) := P.cons _ _
    simp_rw [he, (mixed P U hR).sum n Finset.univ
      (fun a x => P.val a * P.E (countA x) (fun l => f (a::l))), Law.mul]
    have hh (a : A) := ih (fun l => f (a::l))
    simp_rw [hh]

end LiouvilleProblem.Exterior
