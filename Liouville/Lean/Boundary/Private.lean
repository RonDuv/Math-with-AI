import Boundary.Compact
import Boundary.RankEntropy

/-!
# Private writes and generator invariance

When the initial column belongs to the future span with probability
arbitrarily close to one, the harmonic function is invariant by a write
at the present position. Restricting each left translate to the linear
group then gives a harmonic function for the projected law.
-/

open scoped BigOperators
open Equiv Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical Bank RankTest Tensor

variable {A V : Type} [Fintype A] [AddCommGroup V] [Module F V]
variable (g : A → Tensor.Aut V) (v : V) (P : Law (Option A))

theorem harmonic_given {f : Perm V → ℝ} (hf : Harmonic (joint P fair) (symbol g v) f)
    (x : Perm V) (n : ℕ) :
    f x = P.E n (fun l => givenWord g v l (fun y => f (x * y))) := by
  have he := congrFun (walk_harmonic _ _ hf n) x
  rw [walk, joint_mean] at he
  refine he.symm.trans (P.congr n ?_)
  intro l hl
  unfold givenWord
  rw [hl]
  rfl

theorem mean_difference {B : Type} [Fintype B] (Q : Law B) (n : ℕ)
    (f g k : List B → ℝ) (h : ∀ l, |f l - g l| ≤ k l) :
    |Q.E n f - Q.E n g| ≤ Q.E n k := by
  apply abs_le.mpr
  constructor
  · have he := Q.mono n (f := g) (g := fun l => f l + k l)
      fun l _ => by linarith [(abs_le.mp (h l)).1]
    rw [Q.add] at he
    linarith
  · have he := Q.mono n (f := f) (g := fun l => g l + k l)
      fun l _ => by linarith [(abs_le.mp (h l)).2]
    rw [Q.add] at he
    linarith

theorem shift_difference {f : Perm V → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hf : Harmonic (joint P fair) (symbol g v) f) (x : Perm V) (n : ℕ) :
    |f (x * shift v) - f x| ≤ 2*C * P.E n (survives g v) := by
  rw [harmonic_given _ _ _ hf (x * shift v) n, harmonic_given _ _ _ hf x n, ← P.mul]
  apply mean_difference
  intro l
  by_cases hl : v ∈ space g v l
  · have he := given_shift g v l hl (fun y => f (x * y))
    simp only [← mul_assoc] at he
    rw [he, sub_self, abs_zero]
    simp [survives,flag,hl]
  · simp only [survives, flag, hl, not_false_eq_true, ite_true, mul_one]
    apply (abs_sub _ _).trans
    have ht (u : Perm V) := given_bound g v l (φ := fun y => f (u * y)) (fun _ => hb _)
    exact (add_le_add (ht _) (ht _)).trans_eq (two_mul _).symm

theorem harmonic_shift (hp : ∀ ε : ℝ, 0 < ε → ∃ n, P.E n (survives g v) < ε)
    {f : Perm V → ℝ} (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf : Harmonic (joint P fair) (symbol g v) f) (x : Perm V) :
    f (x * shift v) = f x := by
  obtain ⟨C,hC⟩ := hb
  have hc := (abs_nonneg _).trans (hC x)
  have hb' : ∀ y, |f y| ≤ C+1 := fun y => (hC y).trans (by linarith)
  by_contra hn
  have hd := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hd' : 0 < 2*(C+1) := by positivity
  obtain ⟨n,h⟩ := hp (|f (x * shift v) - f x| / (2*(C+1))) (div_pos hd hd')
  rw [lt_div_iff₀ hd', mul_comm] at h
  exact h.not_ge (shift_difference g v P hb' hf x n)

theorem step_of_shift {f : Perm V → ℝ} (hi : ∀ x, f (x * shift v) = f x) (x : Perm V) :
    step (joint P fair) (symbol g v) f x =
      ∑ a, P.val a * f (x * linear (projection g a)) := by
  rw [step, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  cases a <;> simp only [symbol,projection,linear_one,mul_one,hi,joint,fair] <;> ring

theorem projected_harmonic {f : Perm V → ℝ} (hi : ∀ x, f (x * shift v) = f x)
    (hf : Harmonic (joint P fair) (symbol g v) f) (x : Perm V) :
    Harmonic P (projection g) (fun B => f (x * linear B)) := by
  intro B
  have he := hf (x * linear B)
  rw [step_of_shift _ _ _ hi] at he
  simpa only [step, linear_mul, mul_assoc] using he

/-- A single write invariance is sufficient, because the conclusion for
the projected law applies to restrictions of all left translates. -/
theorem invariant_private (hP : ∀ a, 0 < P.val a) (hh : Sublinear P (motion g))
    (hp : ∀ ε : ℝ, 0 < ε → ∃ n, P.E n (survives g v) < ε) :
    Invariant (joint P fair) (symbol g v) := by
  intro f hb hf x a
  have hi := harmonic_shift g v P hp hb hf
  rcases a with ⟨_|a,b⟩
  · cases b
    · simp [symbol]
    · exact hi _
  · have he : endpoint (projection g) = motion g := funext (endpoint_projection g)
    rw [← he] at hh
    obtain ⟨C,hC⟩ := hb
    have hk := invariant_of_sublinear P (projection g) hP hh _
      ⟨C, fun B => hC (x * linear B)⟩ (projected_harmonic g v P hi hf x) 1 (some a)
    simpa only [symbol,one_mul,projection,linear_one,mul_one] using hk

theorem noninvariant_private (hP : ∀ a, 0 < P.val a)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ P.E n (survives g v)) :
    ¬ Invariant (joint P fair) (symbol g v) := by
  intro hi
  exact positive_entropy g v P hP hc (sublinear_of_invariant (joint P fair) (symbol g v)
    (joint_pos P fair hP fair_pos) (a := (none,false)) rfl hi)

end LiouvilleProblem.Boundary
