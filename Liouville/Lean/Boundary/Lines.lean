import Ray.Machine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic line displacements

The six displacement tests are indexed by line type and starting parity.
They use the very same color word as the walk. A stopped second moment
bound is proved by induction on the remaining length.
-/

open scoped BigOperators
open Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical Bank Ray

abbrev Word := List (Option Color)

def within (R : ℕ) (z : ℤ) : Prop := -(R : ℤ) ≤ z ∧ z ≤ (R : ℤ)

def bump (t : Option Bool) (p : Bool) : Option Color → ℤ
  | none => 0
  | some (u,b) => if u = t then (if p = b then 1 else -1) else 0

def parityAfter (t : Option Bool) (p : Bool) : Option Color → Bool
  | none => p
  | some (u,_) => if u = t then !p else p

def displacement (t : Option Bool) : Bool → Word → ℤ
  | _, [] => 0
  | p, s :: l => bump t p s + displacement t (parityAfter t p s) l

def bounded (R : ℕ) (t : Option Bool) : Bool → ℤ → Word → Prop
  | _, d, [] => within R d
  | p, d, s :: l =>
      within R d ∧ bounded R t (parityAfter t p s) (d + bump t p s) l

def safe (R : ℕ) (l : Word) : Prop := ∀ t p, bounded R t p 0 l

theorem bump_bounds (t : Option Bool) (p : Bool) (s : Option Color) :
    -1 ≤ bump t p s ∧ bump t p s ≤ 1 := by
  rcases s with _ | ⟨u,b⟩
  · simp [bump]
  · simp only [bump]
    split_ifs <;> norm_num

theorem phase_after (t : Option Bool) (z : ℤ) (s : Option Color) :
    phase (z + bump t (phase z) s) = parityAfter t (phase z) s := by
  rcases s with _|⟨u,b⟩
  · simp [bump,parityAfter]
  · by_cases h : u = t
    · by_cases hb : phase z = b <;> simp [bump,parityAfter,h,hb,← sub_eq_add_neg]
    · simp [bump,parityAfter,h]

theorem bounded_now {R : ℕ} {t : Option Bool} {p : Bool} {d : ℤ} {l : Word}
    (h : bounded R t p d l) : within R d := by
  cases l with
  | nil => exact h
  | cons => exact h.1

theorem bounded_final {R : ℕ} {t : Option Bool} {p : Bool} {d : ℤ} {l : Word}
    (h : bounded R t p d l) : within R (d + displacement t p l) := by
  induction l generalizing p d with
  | nil => simpa [displacement] using bounded_now h
  | cons s l ih =>
    rw [displacement, ← add_assoc]
    exact ih h.2

theorem safe_displacement {R : ℕ} {l : Word} (h : safe R l) (t : Option Bool) (p : Bool) :
    within R (displacement t p l) := by
  simpa using bounded_final (h t p)

variable (W : Charge)

theorem mean_bump (t : Option Bool) (p : Bool) :
    ∑ s, W.law.val s * (bump t p s : ℝ) = 0 := by
  rcases t with _|(_|_) <;> cases p <;>
    simp [Fintype.sum_option, Fintype.sum_prod_type, bump]

theorem bump_sq (t : Option Bool) (p : Bool) (s : Option Color) :
    (bump t p s : ℝ)^2 ≤ 1 := by
  have hb := bump_bounds t p s
  exact_mod_cast (show (bump t p s)^2 ≤ 1 by nlinarith [hb.1,hb.2])

theorem mean_square_step (t : Option Bool) (p : Bool) (d : ℤ) (n : ℕ) :
    ∑ s, W.law.val s * ((((d + bump t p s : ℤ) : ℝ))^2 + n) ≤
      (d : ℝ)^2 + ((n+1 : ℕ) : ℝ) := by
  let c : ℝ := (d : ℝ)^2 + ((n+1 : ℕ) : ℝ)
  calc
    _ ≤ ∑ s, (W.law.val s * c + 2*d * (W.law.val s * (bump t p s : ℝ))) := by
      apply sum_le_sum
      intro s _
      have he := mul_le_mul_of_nonneg_left (bump_sq t p s) (W.law.nonneg s)
      unfold c
      push_cast
      linarith
    _ = _ := by rw [sum_add_distrib, ← sum_mul, W.law.norm, ← mul_sum,
      mean_bump, mul_zero, add_zero, one_mul]

theorem prob_escape (R : ℕ) (t : Option Bool) (p : Bool) (d : ℤ) (n : ℕ) :
    (R : ℝ)^2 * W.law.prob n (fun l => ¬bounded R t p d l) ≤ (d : ℝ)^2 + n := by
  have outside (p : Bool) (d : ℤ) (n : ℕ) (hd : ¬within R d) :
      (R : ℝ)^2 * W.law.prob n (fun l => ¬bounded R t p d l) ≤ (d : ℝ)^2 + n := by
    have hp : W.law.prob n (fun l => ¬bounded R t p d l) ≤ 1 :=
      W.law.le _ fun _ _ => bit_le _
    have hu : (R : ℝ)^2 ≤ (d : ℝ)^2 := by
      have h : d < -(R : ℤ) ∨ (R : ℤ) < d := by unfold within at hd; omega
      have hz : (R : ℤ)^2 ≤ d^2 := by
        rcases h with h|h <;> nlinarith [Int.natCast_nonneg R]
      exact_mod_cast hz
    exact (mul_le_of_le_one_right (sq_nonneg _) hp).trans
      (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  induction n generalizing p d with
  | zero =>
    by_cases hd : within R d
    · simpa [Law.prob, Law.zero, bounded, bit, hd] using sq_nonneg (d : ℝ)
    · exact outside p d _ hd
  | succ n ih =>
    by_cases hd : within R d
    · refine le_trans ?_ (mean_square_step W t p d n)
      rw [Law.prob, W.law.cons, mul_sum]
      apply sum_le_sum
      intro s _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (W.law.nonneg s)
      simpa only [bounded,hd,true_and,Law.prob] using
        ih (parityAfter t p s) (d + bump t p s)
    · exact outside p d _ hd

theorem prob_not_safe (R n : ℕ) :
    (R : ℝ)^2 * W.law.prob n (fun l => ¬safe R l) ≤ 6 * n := by
  let B (c : Color) (l : Word) := ¬bounded R c.1 c.2 0 l
  have hu : W.law.prob n (fun l => ¬safe R l) ≤ ∑ c, W.law.prob n (B c) := by
    apply W.law.union_finset _ univ B
    intro l _ h
    unfold safe at h
    push Not at h
    obtain ⟨t,p,hp⟩ := h
    exact ⟨(t,p),mem_univ _,hp⟩
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _c : Color, (n : ℝ) := by
      apply sum_le_sum
      intro c _
      simpa only [Int.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_add] using
        prob_escape W R c.1 c.2 0 n
    _ = _ := by norm_num [Color, Fintype.card_prod]

end LiouvilleProblem.Boundary
