import Boundary.Variance
import Mathlib.Algebra.Group.Subgroup.Map

/-! Finite-time accessibility and a bound on the cost of delaying a test. -/
open scoped BigOperators
open Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Posterior
open Bank Boundary

variable {A G : Type} [Fintype A] [Group G] (P : Law A) (s : A → G)

theorem cut_walk (n m : ℕ) (f : G → ℝ) (x : G) :
    walk P s (n+m) f x = walk P s n (walk P s m f) x := by
  simp only [walk, P.split n m, endpoint_append, mul_assoc]

theorem walk_le {f g : G → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : G) :
    walk P s n f x ≤ walk P s n g x := P.mono n fun _ _ => h _

theorem walk_pos {f : G → ℝ} (h : ∀ x, 0 ≤ f x) (n : ℕ) (x : G) :
    0 ≤ walk P s n f x := by
  have hx : walk P s n (fun _ => 0) x = 0 := P.const _ _
  exact hx.ge.trans (walk_le P s h n x)

theorem walk_diff (n : ℕ) (f g : G → ℝ) (x : G) :
    walk P s n (fun y => f y - g y) x = walk P s n f x - walk P s n g x := by
  induction n generalizing x with
  | zero => simp only [walk_zero]
  | succ n ih =>
    simp only [walk_succ, funext ih, step_sub]

theorem square_walk (n : ℕ) (f : G → ℝ) (x : G) :
    walk P s n f x ^ 2 ≤ walk P s n (fun y => f y ^ 2) x := by
  induction n generalizing x with
  | zero => simp only [walk_zero, le_refl]
  | succ n ih =>
    rw [walk_succ, walk_succ]
    exact (step_sq P s _ x).trans (step_mono P s ih x)

/-- A specified path of probability at least c brings the walk from a to x. -/
def Reach (a x : G) : Prop :=
  ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ u : G → ℝ, (∀ y, 0 ≤ u y) → c * u x ≤ walk P s k u a

theorem reach_step (hp : ∀ i, 0 < P.val i) {a x : G} (hx : Reach P s a x) (i : A) :
    Reach P s a (x * s i) := by
  obtain ⟨k,c,hc,hw⟩ := hx
  refine ⟨k+1,c * P.val i,mul_pos hc (hp i),?_⟩
  intro u hu
  have hn (y : G) : 0 ≤ step P s u y :=
    sum_nonneg fun j _ => mul_nonneg (P.nonneg _) (hu _)
  have hl : P.val i * u (x*s i) ≤ step P s u x :=
    single_le_sum (s := univ) (f := fun j => P.val j * u (x*s j))
      (fun j _ => mul_nonneg (P.nonneg _) (hu _)) (mem_univ i)
  have hs : walk P s 1 u = step P s u := by
    ext y
    rw [show 1 = 0+1 by rfl, walk_succ, show walk P s 0 u = u from funext (walk_zero _ _ _)]
  rw [cut_walk, hs, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl hc.le).trans (hw _ hn)

theorem reachable (hp : ∀ i, 0 < P.val i) (hgen : Subgroup.closure (Set.range s) = ⊤)
    (hi : ∀ i, ∃ j, s j = (s i)⁻¹) (a x : G) : Reach P s a x := by
  have h (y : G) (hy : y ∈ Subgroup.closure (Set.range s)) : Reach P s a (a*y) := by
    induction hy using Subgroup.closure_induction_right with
    | one => exact ⟨0,1,one_pos,fun f _ => by simp [walk_zero]⟩
    | mul_right z _ w hw ih =>
      obtain ⟨i,rfl⟩ := hw
      rw [← mul_assoc]
      exact reach_step _ _ hp ih i
    | mul_inv_cancel z _ w hw ih =>
      obtain ⟨i,rfl⟩ := hw
      obtain ⟨j,hj⟩ := hi i
      rw [← mul_assoc, ← hj]
      exact reach_step _ _ hp ih j
  simpa using h (a⁻¹*x) (by simp [hgen])

/-- A quadratic error at a fixed start controls a delayed difference at every
reachable start. The delay permits conditioning on one path without a time
dependent loss. -/
theorem delayed {a : G} (hx : ∀ x, Reach P s a x)
    (f : ℕ → G → ℝ) (v : ℕ → ℝ)
    (he : ∀ n m, walk P s n (fun y => (f n y - walk P s m (f (n+m)) y)^2) a ≤
      v n - v (n+m)) :
    ∀ x : G, ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ,
      c * (walk P s n (f (n+k)) x - walk P s (n+m) (f (n+m+k)) x)^2 ≤
        v (n+k) - v (n+m+k) := by
  intro x
  obtain ⟨k,c,hc,hr⟩ := hx x
  refine ⟨k,c,hc,?_⟩
  intro n m
  let u := fun y => f (n+k) y - walk P s m (f (n+m+k)) y
  have ht := hr (walk P s n (fun y => u y ^ 2)) (walk_pos P s (fun _ => sq_nonneg _) n)
  rw [← cut_walk, Nat.add_comm k n] at ht
  have hw := mul_le_mul_of_nonneg_left (square_walk P s n u x) hc.le
  have hd := he (n+k) m
  rw [Nat.add_right_comm n k m] at hd
  have hu : walk P s n u x =
      walk P s n (f (n+k)) x - walk P s (n+m) (f (n+m+k)) x := by
    rw [cut_walk P s n m, ← walk_diff]
  rw [hu] at hw
  exact hw.trans (ht.trans hd)

end LiouvilleProblem.Posterior
