import OutF3.Braid.Sparse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Recovering positive braids at the constant term

The vector `test w` is the image of the vector of ones at z = 0. A zero
simple coordinate permits one to extract that generator on the left, using
only Artin relations and the two-step propagation of zeros for adjacent
generators. We do not assume that a positive braid monoid embeds.
-/

namespace OutF3.Braid.Krammer

open Matrix

section ConstantTerms

private def constant (i : Row) : List Term → ℤ
  | [] => 0
  | t :: v => (if i = t.row ∧ t.deg = 0 then t.coef else 0) + constant i v

private theorem ev_zero (i : Row) (v : List Term) :
    ev (0 : ℤ) v i = constant i v := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [ev_cons, Pi.add_apply, ih, constant]
    by_cases h : i = t.row <;> by_cases hd : t.deg = 0 <;>
      simp [Term.vec, Term.val, h, hd, zero_pow]

set_option maxHeartbeats 1500000

private theorem nonneg : ∀ (k : Fin 6) (i j : Row), 0 ≤ constant i (col k j) := by
  decide +kernel

private theorem vanish : ∀ (k : Fin 6) (j : Row), constant (simple k) (col k j) = 0 := by
  decide +kernel

private theorem self_pos :
    ∀ i k, i ≠ k → 0 < constant (simple i) (col k (simple i)) := by
  decide +kernel

private theorem near_pos : ∀ i k, Near i k →
    0 < constant (simple i) (col k (long i k)) ∧
    0 < constant (long i k) (col i (simple k)) := by
  decide +kernel

private theorem gen_zero (k : Fin 6) (i j : Row) : gen (0 : ℤ) k i j = constant i (col k j) :=
  ev_zero _ _

/-- Entrywise nonnegativity at the constant term. -/
theorem gen_nonneg (k : Fin 6) (i j : Row) : 0 ≤ gen (0 : ℤ) k i j := by
  rw [gen_zero]
  exact nonneg k i j

end ConstantTerms

def test (w : Word) : Row → ℤ := prod (0 : ℤ) w *ᵥ 1

@[simp] theorem test_nil (i : Row) : test [] i = 1 := by
  rw [test, prod_nil, one_mulVec]
  rfl

theorem test_cons (k : Fin 6) (w : Word) (i : Row) :
    test (k :: w) i = ∑ j, gen (0 : ℤ) k i j * test w j := by
  rw [test, prod_cons, ← mulVec_mulVec]
  rfl

theorem test_nonneg (w : Word) (i : Row) : 0 ≤ test w i := by
  induction w generalizing i with
  | nil => simp
  | cons k w ih =>
    rw [test_cons]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (gen_nonneg k i j) (ih j)

@[simp] theorem head_zero (k : Fin 6) (w : Word) : test (k :: w) (simple k) = 0 := by
  rw [test_cons]
  exact Finset.sum_eq_zero fun j _ => by rw [gen_zero, vanish, zero_mul]

private theorem propagate {k : Fin 6} {w : Word} {i j : Row}
    (h : test (k :: w) i = 0) (hp : 0 < gen (0 : ℤ) k i j) : test w j = 0 := by
  rw [test_cons] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (gen_nonneg k i a) (test_nonneg w a)).mp h j (Finset.mem_univ _)
  exact (mul_eq_zero.mp h0).resolve_left hp.ne'

def elt (w : Word) : B7 := (w.map σ).prod

@[simp] theorem elt_nil : elt [] = 1 := rfl
@[simp] theorem elt_cons (i : Fin 6) (w : Word) : elt (i :: w) = σ i * elt w := rfl
@[simp] theorem elt_append (v w : Word) : elt (v ++ w) = elt v * elt w := by simp [elt]
@[simp] theorem elt_twist : elt twist = fullTwist := by
  simp [twist, rot, fullTwist, rotation, pow_succ, mul_assoc]

/-- The test can be used with any homomorphism which distinguishes unequal
test vectors. In particular it suffices to specialize a polynomial matrix
representation at a single transcendental complex number. -/
theorem extract (compat : ∀ v w, elt v = elt w → test v = test w)
    (v : Word) (i : Fin 6) (h : test v (simple i) = 0) :
    ∃ w : Word, v.length = w.length + 1 ∧ elt v = σ i * elt w := by
  match v with
  | [] => simp at h
  | k :: v =>
    by_cases he : i = k
    · subst k
      exact ⟨v, rfl, rfl⟩
    have hi : test v (simple i) = 0 :=
      propagate h (by rw [gen_zero]; exact self_pos i k he)
    obtain ⟨u, hu, hv⟩ := extract compat v i hi
    by_cases hf : Far i k
    · refine ⟨k :: u, by simp [hu], ?_⟩
      rw [elt_cons, hv, ← mul_assoc, far hf.symm, mul_assoc, elt_cons]
    have hn : Near i k := by unfold Far at hf; unfold Near; omega
    have hl : test v (long i k) = 0 :=
      propagate h (by rw [gen_zero]; exact (near_pos i k hn).1)
    rw [compat v (i :: u) hv] at hl
    have hk : test u (simple k) = 0 :=
      propagate hl (by rw [gen_zero]; exact (near_pos i k hn).2)
    obtain ⟨w, hw, hwu⟩ := extract compat u k hk
    refine ⟨k :: i :: w, by simp [hu, hw], ?_⟩
    rw [elt_cons, hv, hwu, ← mul_assoc, ← mul_assoc, near hn.symm]
    simp [mul_assoc]
termination_by v.length
decreasing_by all_goals simp only [List.length_cons]; omega

/-- Separation of all positive words, with equality concluded in B7. -/
theorem separate {G : Type} [Group G] (ρ : B7 →* G)
    (hρ : ∀ v w, ρ (elt v) = ρ (elt w) → test v = test w)
    (v w : Word) (h : ρ (elt v) = ρ (elt w)) : elt v = elt w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons k w =>
      have he := congrFun (hρ _ _ h) (simple k)
      simp at he
  | cons i v ih =>
    have hz : test w (simple i) = 0 := by rw [← hρ _ _ h, head_zero]
    obtain ⟨u, _, hw⟩ := extract (fun a b he => hρ a b (congrArg ρ he)) w i hz
    rw [elt_cons, hw, map_mul, map_mul] at h
    rw [elt_cons, hw, ih u (mul_left_cancel h)]

end OutF3.Braid.Krammer
