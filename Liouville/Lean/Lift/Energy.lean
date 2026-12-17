import Problem

/-!
For a harmonic function `f` of the product walk, its difference from either
coordinate average is harmonic too. A nonzero difference would force the
expected square of `f` to grow at least linearly. The proof below encodes
that growth by induction on finite times and uses no convergence theorem.
-/

open scoped BigOperators
open Finset
set_option autoImplicit false

namespace LiouvilleProblem.Lift

noncomputable section
variable {G : Type} {μ : G →₀ ℝ}

/-- Integration against one finite law. -/
def mean (μ : G →₀ ℝ) (f : G → ℝ) : ℝ :=
  ∑ s ∈ μ.support, μ s * f s

theorem mean_add (μ : G →₀ ℝ) (f g : G → ℝ) :
    mean μ (fun s => f s + g s) = mean μ f + mean μ g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (μ : G →₀ ℝ) (f g : G → ℝ) :
    mean μ (fun s => f s - g s) = mean μ f - mean μ g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_mul (μ : G →₀ ℝ) (c : ℝ) (f : G → ℝ) :
    mean μ (fun s => c * f s) = c * mean μ f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Group G]

theorem mean_const (hμ : Admissible μ) (c : ℝ) :
    mean μ (fun _ => c) = c := by
  rw [mean, ← sum_mul, hμ.2.1, one_mul]

theorem mean_mono (hμ : Admissible μ) {f g : G → ℝ} (h : ∀ s, f s ≤ g s) :
    mean μ f ≤ mean μ g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hμ.1 s)

/-- A single atom contributes at most the entire variance. -/
theorem atom_variance_le (hμ : Admissible μ) (s : G) (hs : s ∈ μ.support)
    (u : G → ℝ) :
    μ s * (u s - mean μ u) ^ 2 ≤ mean μ (fun x => (u x) ^ 2) - (mean μ u) ^ 2 := by
  calc
    _ ≤ mean μ (fun x => (u x - mean μ u) ^ 2) :=
      single_le_sum (f := fun x => μ x * (u x - mean μ u) ^ 2)
        (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _)) hs
    _ = _ := by
      have e (x : G) : (u x - mean μ u) ^ 2 =
          (u x) ^ 2 - (2 * mean μ u) * u x + (mean μ u) ^ 2 := by ring
      simp_rw [e]
      rw [mean_add, mean_sub, mean_mul, mean_const hμ]
      ring

theorem sq_mean_le (hμ : Admissible μ) (h1 : 0 < μ 1) (u : G → ℝ) :
    (mean μ u) ^ 2 ≤ mean μ (fun s => (u s) ^ 2) := by
  have hs := Finsupp.mem_support_iff.mpr h1.ne'
  exact sub_nonneg.mp ((mul_nonneg h1.le (sq_nonneg _)).trans (atom_variance_le hμ 1 hs u))

/-- Averaging on the first coordinate. -/
def first (μ : G →₀ ℝ) (f : G → G → ℝ) (x y : G) : ℝ :=
  mean μ (fun s => f (x * s) y)

/-- Averaging on the second coordinate. -/
def second (μ : G →₀ ℝ) (f : G → G → ℝ) (x y : G) : ℝ :=
  mean μ (fun t => f x (y * t))

/-- Averaging on both coordinates with independent samples. -/
def both (μ : G →₀ ℝ) (f : G → G → ℝ) := first μ (second μ f)

/-- The two coordinate averages commute, even on a noncommutative group. -/
theorem first_second (μ : G →₀ ℝ) (f : G → G → ℝ) :
    first μ (second μ f) = second μ (first μ f) := by
  funext x y
  simp only [first, second, mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem both_mono (hμ : Admissible μ) {f g : G → G → ℝ}
    (h : ∀ x y, f x y ≤ g x y) (x y : G) :
    both μ f x y ≤ both μ g x y :=
  mean_mono hμ fun _ => mean_mono hμ fun _ => h _ _

theorem both_const (hμ : Admissible μ) (c : ℝ) (x y : G) :
    both μ (fun _ _ => c) x y = c := by
  simp only [both, first, second, mean_const hμ]

theorem both_add (μ : G →₀ ℝ) (f g : G → G → ℝ) (x y : G) :
    both μ (fun a b => f a b + g a b) x y = both μ f x y + both μ g x y := by
  simp only [both, first, second, mean_add]

theorem both_sub (μ : G →₀ ℝ) (f g : G → G → ℝ) (x y : G) :
    both μ (fun a b => f a b - g a b) x y = both μ f x y - both μ g x y := by
  simp only [both, first, second, mean_sub]

theorem both_mul (μ : G →₀ ℝ) (c : ℝ) (f : G → G → ℝ) (x y : G) :
    both μ (fun a b => c * f a b) x y = c * both μ f x y := by
  simp only [both, first, second, mean_mul]

theorem sq_both_le (hμ : Admissible μ) (h1 : 0 < μ 1) (f : G → G → ℝ) (x y : G) :
    (both μ f x y) ^ 2 ≤ both μ (fun a b => (f a b) ^ 2) x y := by
  unfold both first second
  apply (sq_mean_le hμ h1 _).trans
  exact mean_mono hμ fun _ => sq_mean_le hμ h1 _

/-- The event of not moving in the first coordinate exposes the discrepancy
from the second-coordinate average. -/
theorem both_energy_le (hμ : Admissible μ) (h1 : 0 < μ 1)
    {f : G → G → ℝ} (hf : both μ f = f) (x y : G) :
    (f x y) ^ 2 + μ 1 * (second μ f x y - f x y) ^ 2 ≤
      both μ (fun a b => (f a b) ^ 2) x y := by
  have ha := atom_variance_le hμ 1 (Finsupp.mem_support_iff.mpr h1.ne')
    (fun s => second μ f (x * s) y)
  rw [mul_one] at ha
  change μ 1 * (second μ f x y - both μ f x y) ^ 2 ≤
    mean μ (fun s => (second μ f (x * s) y) ^ 2) - (both μ f x y) ^ 2 at ha
  rw [hf] at ha
  apply (le_sub_iff_add_le'.mp ha).trans
  exact mean_mono hμ fun _ => sq_mean_le hμ h1 _

/-- The discrepancy from second-coordinate harmonicity is itself harmonic.
Its squared value grows a linear coefficient in this finite-time estimate. -/
theorem energy_bound (hμ : Admissible μ) (h1 : 0 < μ 1)
    {f : G → G → ℝ} (hf : both μ f = f) {C : ℝ} (hC : ∀ x y, |f x y| ≤ C)
    (n : ℕ) (x y : G) :
    (f x y) ^ 2 + ((n : ℝ) * μ 1) * (second μ f x y - f x y) ^ 2 ≤ C ^ 2 := by
  let d := fun a b => second μ f a b - f a b
  have hd : both μ d = d := by
    have hc : both μ (second μ f) = second μ (both μ f) := first_second μ (second μ f)
    funext a b
    dsimp only [d]
    rw [both_sub, hc, hf]
  have hJ (a b : G) : (d a b) ^ 2 ≤ both μ (fun u v => (d u v) ^ 2) a b := by
    have hj := sq_both_le hμ h1 d a b
    rwa [hd] at hj
  change (f x y) ^ 2 + ((n : ℝ) * μ 1) * (d x y) ^ 2 ≤ C ^ 2
  induction n generalizing x y with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, add_zero, sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg _) (hC x y) 2)
  | succ n ih =>
    have h := both_mono (f := fun a b => (f a b) ^ 2 + ((n : ℝ) * μ 1) * (d a b) ^ 2)
      (g := fun _ _ => C ^ 2) hμ ih x y
    rw [both_add, both_mul, both_const hμ] at h
    have he : (f x y) ^ 2 + μ 1 * (d x y) ^ 2 ≤
        both μ (fun a b => (f a b) ^ 2) x y := both_energy_le hμ h1 hf x y
    have hj := mul_le_mul_of_nonneg_left (hJ x y) (mul_nonneg (Nat.cast_nonneg n) h1.le)
    rw [Nat.cast_succ]
    linarith only [he, hj, h]

/-- A bounded fixed point of the product of two identical coordinate walks is
fixed separately by the second walk, provided the law can hold. -/
theorem second_fixed (hμ : Admissible μ) (h1 : 0 < μ 1)
    {f : G → G → ℝ} (hf : both μ f = f) {C : ℝ} (hC : ∀ x y, |f x y| ≤ C) :
    second μ f = f := by
  funext x y
  by_contra hne
  have hp := mul_pos h1 (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / (μ 1 * (second μ f x y - f x y) ^ 2))
  have hlt := (div_lt_iff₀ hp).mp hn
  linarith only [hlt, sq_nonneg (f x y), energy_bound hμ h1 hf hC n x y]

/-- The product walk of a lazy Liouville law has only constant bounded harmonic functions. -/
theorem both_liouville (hμ : Admissible μ) (h1 : 0 < μ 1) (hL : Liouville μ)
    {f : G → G → ℝ} (hf : both μ f = f) {C : ℝ} (hC : ∀ x y, |f x y| ≤ C)
    (a b x y : G) : f a b = f x y := by
  have hs := second_fixed hμ h1 hf hC
  have ha : first μ f = f := by
    unfold both at hf
    rwa [hs] at hf
  calc
    f a b = f a y := hL (f a) ⟨C, hC a⟩
      (fun t => (congrFun (congrFun hs a) t).symm) b y
    _ = f x y := hL (fun s => f s y) ⟨C, fun s => hC s y⟩
      (fun s => (congrFun (congrFun ha s) y).symm) a x

end
end LiouvilleProblem.Lift
