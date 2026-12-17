import Boundary.Entropy

/-!
# Harmonic functions and small entropy

Letters need not have distinct images in the group. The arguments use no
countability assumption on the group and no symmetry assumption on the law.
-/

open scoped BigOperators
open Finset
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Bank

variable {A G : Type} [Fintype A] [Group G] (P : Law A) (s : A → G)

/-- The product of the letters, in chronological order. -/
def endpoint (l : List A) : G := (l.map s).prod

omit [Fintype A] in
@[simp] theorem endpoint_nil : endpoint s [] = 1 := rfl

omit [Fintype A] in
@[simp] theorem endpoint_cons (a : A) (l : List A) :
    endpoint s (a :: l) = s a * endpoint s l := by simp [endpoint]

omit [Fintype A] in
theorem endpoint_append (l k : List A) :
    endpoint s (l ++ k) = endpoint s l * endpoint s k := by simp [endpoint]

def step (f : G → ℝ) (x : G) : ℝ := ∑ a, P.val a * f (x * s a)

def walk (n : ℕ) (f : G → ℝ) (x : G) : ℝ :=
  P.E n fun l => f (x * endpoint s l)

def Harmonic (f : G → ℝ) : Prop := ∀ x, f x = step P s f x

def Invariant : Prop :=
  ∀ f : G → ℝ, (∃ C : ℝ, ∀ x, |f x| ≤ C) → Harmonic P s f →
    ∀ x a, f (x * s a) = f x

theorem walk_zero (f : G → ℝ) (x : G) : walk P s 0 f x = f x := by
  simp [walk, P.zero]

theorem walk_succ (n : ℕ) (f : G → ℝ) (x : G) :
    walk P s (n+1) f x = step P s (walk P s n f) x := by
  simp [walk, P.cons, step, mul_assoc]

theorem walk_harmonic {f : G → ℝ} (hf : Harmonic P s f) (n : ℕ) :
    walk P s n f = f := by
  induction n with
  | zero => exact funext (walk_zero P s _)
  | succ n ih =>
    funext x
    rw [walk_succ, ih]
    exact (hf x).symm

theorem walk_bound {f : G → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (n : ℕ) (x : G) :
    |walk P s n f x| ≤ C := by
  refine abs_le.mpr ⟨?_, P.le _ fun _ _ => (abs_le.mp (hf _)).2⟩
  unfold walk
  rw [← P.const n (-C)]
  exact P.mono _ fun _ _ => (abs_le.mp (hf _)).1

theorem walk_one (n : ℕ) (f : G → ℝ) :
    walk P s n f 1 = P.E n (fun l => f (endpoint s l)) := by simp [walk]

theorem entropy_step (n : ℕ) :
    entropy P (endpoint s) (n+1) - entropy P (endpoint s) n =
      ∑ a, P.val a * gain P (endpoint s) n a := by
  have he (a : A) : entropy P (fun l => endpoint s (a::l)) n =
      entropy P (endpoint s) n := by
    simp_rw [endpoint_cons]
    exact entropy_injective _ _ _ (i := fun x => s a * x) (mul_right_injective _)
  rw [entropy_increments]
  simp_rw [he, mul_add]
  rw [sum_add_distrib, ← sum_mul, P.norm, one_mul, add_sub_cancel_right]

theorem gain_le_increment (hP : ∀ a, 0 < P.val a) (n : ℕ) (a : A) :
    P.val a * gain P (endpoint s) n a ≤
      entropy P (endpoint s) (n+1) - entropy P (endpoint s) n := by
  rw [entropy_step]
  exact single_le_sum (f := fun b => P.val b * gain P (endpoint s) n b)
    (fun b _ => mul_nonneg (P.nonneg b) (gain_nonneg P (endpoint s) n hP b))
    (mem_univ a)

/-- Nonzero variation of a bounded harmonic function forces positive
information about the first letter at every horizon. -/
theorem harmonic_gain (hP : ∀ a, 0 < P.val a) {f : G → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (hf : Harmonic P s f) (x : G) (a : A) (n : ℕ) :
    (f (x * s a) - f x)^2 ≤ gain P (endpoint s) n a * (4*C^2) := by
  have h := gain_lower P (endpoint s) n hP a (f := fun y => f (x * y))
    (fun _ => hb _)
  simp_rw [endpoint_cons, ← mul_assoc x] at h
  change (walk P s n f (x * s a) - walk P s (n+1) f x)^2 ≤ _ at h
  rwa [walk_harmonic _ _ hf, walk_harmonic _ _ hf] at h

theorem invariant_of_sublinear (hP : ∀ a, 0 < P.val a)
    (hh : Sublinear P (endpoint s)) : Invariant P s := by
  rintro f ⟨C,hb⟩ hf x a
  by_contra hne
  have hc : 0 < C := by
    have h := (abs_nonneg _).trans (hb x)
    exact h.lt_of_ne (fun h0 => hne (by
      have h₁ := abs_le.mp (hb (x * s a))
      have h₂ := abs_le.mp (hb x)
      linarith))
  let δ := P.val a * (f (x * s a) - f x)^2 / (4*C^2)
  have hd : 0 < δ := div_pos (mul_pos (hP a) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (by positivity)
  have hs (n : ℕ) :
      δ ≤ entropy P (endpoint s) (n+1) - entropy P (endpoint s) n := by
    refine le_trans ?_ (gain_le_increment P s hP n a)
    rw [div_le_iff₀ (by positivity : 0 < 4*C^2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (harmonic_gain P s hP hb hf x a n) (P.nonneg a)
  have hg (n : ℕ) : δ * n ≤ entropy P (endpoint s) n := by
    induction n with
    | zero => simp [entropy_zero]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one]
      linarith [hs n]
  obtain ⟨n,hn⟩ := hh δ hd
  exact (hg n).not_gt hn

end LiouvilleProblem.Boundary
