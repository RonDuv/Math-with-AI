import Boundary.Walk

/-!
# Uniform time smoothing with a holding letter

A one-step variance estimate and Jensen give a pointwise bound on the
difference of consecutive iterates, uniform over all bounded observables.
-/

open scoped BigOperators
open Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Bank
variable {A G : Type} [Fintype A] [Group G] (P : Law A) (s : A → G)

theorem step_const (x : G) (c : ℝ) : step P s (fun _ => c) x = c := by
  simp [step, ← sum_mul, P.norm]

theorem step_mono {f g : G → ℝ} (h : ∀ x, f x ≤ g x) (x : G) :
    step P s f x ≤ step P s g x :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _) (P.nonneg a)

theorem step_add (f g : G → ℝ) (x : G) :
    step P s (fun y => f y + g y) x = step P s f x + step P s g x := by
  simp [step, mul_add, sum_add_distrib]

theorem step_sub (f g : G → ℝ) (x : G) :
    step P s (fun y => f y - g y) x = step P s f x - step P s g x := by
  simp [step, mul_sub, sum_sub_distrib]

theorem step_mul (c : ℝ) (f : G → ℝ) (x : G) :
    step P s (fun y => c * f y) x = c * step P s f x := by
  rw [step, step, mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem step_variance (f : G → ℝ) (x : G) :
    step P s (fun y => (f y - step P s f x)^2) x =
      step P s (fun y => f y ^ 2) x - (step P s f x)^2 := by
  have he (y : G) : (f y - step P s f x)^2 =
      f y ^ 2 - (2 * step P s f x) * f y + (step P s f x)^2 := by ring
  simp_rw [he]
  rw [step_add, step_sub, step_mul, step_const]
  ring

theorem step_sq (f : G → ℝ) (x : G) :
    (step P s f x)^2 ≤ step P s (fun y => f y ^ 2) x := by
  rw [← sub_nonneg, ← step_variance]
  exact sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (sq_nonneg _)

theorem step_hold {a : A} (ha : s a = 1) (f : G → ℝ) (x : G) :
    P.val a * (f x - step P s f x)^2 + (step P s f x)^2 ≤
      step P s (fun y => f y ^ 2) x := by
  rw [← le_sub_iff_add_le, ← step_variance]
  have h := single_le_sum (s := univ) (a := a)
    (f := fun b => P.val b * (f (x * s b) - step P s f x)^2)
    (fun b _ => mul_nonneg (P.nonneg b) (sq_nonneg _)) (mem_univ _)
  simpa only [ha, mul_one, step] using h

theorem walk_smoothing {a : A} (ha : s a = 1)
    {f : G → ℝ} (hf : ∀ x, |f x| ≤ 1) (n : ℕ) (x : G) :
    (n+1 : ℝ) * P.val a * (walk P s n f x - walk P s (n+1) f x)^2 +
      walk P s (n+1) f x ^ 2 ≤ 1 := by
  have hv (m : ℕ) (y : G) :
      P.val a * (walk P s m f y - walk P s (m+1) f y)^2 +
        walk P s (m+1) f y ^ 2 ≤ step P s (fun z => walk P s m f z ^ 2) y := by
    rw [walk_succ]
    exact step_hold _ _ ha _ _
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul]
    refine (hv 0 x).trans ((step_mono P s (g := fun _ => 1) ?_ x).trans_eq (step_const _ _ _ _))
    intro y
    rw [walk_zero]
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf y) 2
  | succ n ih =>
    have h₁ := (step_mono P s (g := fun _ => 1) ih x).trans_eq (step_const _ _ _ _)
    rw [step_add, step_mul] at h₁
    have h₂ := step_sq P s (fun y => walk P s n f y - walk P s (n+1) f y) x
    rw [step_sub, ← walk_succ, ← walk_succ] at h₂
    have hc : 0 ≤ (n+1 : ℝ) * P.val a :=
      mul_nonneg (by positivity) (P.nonneg _)
    have h₃ := mul_le_mul_of_nonneg_left h₂ hc
    rw [Nat.cast_succ]
    linarith only [h₁, h₃, hv (n+1) x]

end LiouvilleProblem.Boundary
