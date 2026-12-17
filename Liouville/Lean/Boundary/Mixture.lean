import Boundary.Entropy

/-! Entropy bounds by revealing part of each step and by bounding atom masses. -/

open scoped BigOperators
open Finset Real
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical Bank

variable {A B X : Type} [Fintype A] [Fintype B] (P : Law A) (Q : Law B)

/-- Independent choices in the same step. -/
def joint : Law (A × B) where
  val ab := P.val ab.1 * Q.val ab.2
  nonneg ab := mul_nonneg (P.nonneg _) (Q.nonneg _)
  norm := by simp [Fintype.sum_prod_type, ← mul_sum, Q.norm, P.norm]

theorem joint_pos (hP : ∀ a, 0 < P.val a) (hQ : ∀ b, 0 < Q.val b) (ab : A × B) :
    0 < (joint P Q).val ab := mul_pos (hP _) (hQ _)

theorem joint_mean (n : ℕ) (f : List (A × B) → ℝ) :
    (joint P Q).E n f = P.E n (fun l => Q.E n (fun r => f (l.zip r))) := by
  induction n generalizing f with
  | zero => simp [Law.zero]
  | succ n ih =>
    rw [Law.cons, Law.cons, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp_rw [ih, Law.cons Q, List.zip_cons_cons]
    rw [P.sum n univ (fun b l => Q.val b * Q.E n (fun r => f ((a,b) :: l.zip r))),
      mul_sum]
    apply sum_congr rfl
    intro b _
    rw [P.mul]
    exact mul_assoc _ _ _

theorem mass_pos (hP : ∀ a, 0 < P.val a) (Z : List A → X) (n : ℕ)
    (x : X) (hx : x ∈ outcomes Z n) : 0 < mass P Z n x := by
  obtain ⟨l, _, rfl⟩ := mem_image.mp hx
  unfold mass Law.prob Law.E RankTest.avg
  refine sum_pos' (fun w _ =>
    mul_nonneg (prod_nonneg fun _ _ => P.nonneg _) (bit_nonneg _)) ⟨l,mem_univ _,?_⟩
  exact mul_pos (prod_pos fun _ _ => hP _) (by simp [bit])

theorem mass_eq_zero (Z : List A → X) (n : ℕ)
    (x : X) (hx : x ∉ outcomes Z n) : mass P Z n x = 0 := by
  rw [mass, Law.prob, ← P.const n 0]
  apply P.congr
  intro l hl
  have h : Z l ≠ x := by
    rintro rfl
    exact hx (mem_outcomes Z n _ hl)
  simp [bit, h]

/-- An upper bound on every atom gives a lower bound on entropy. -/
theorem entropy_of_peak (hP : ∀ a, 0 < P.val a) (Z : List A → X) (n : ℕ)
    (c : ℝ) (h : ∀ x, mass P Z n x ≤ exp (-c)) : c ≤ entropy P Z n := by
  rw [entropy, ← P.const n c]
  apply P.mono
  intro l hl
  rw [le_neg]
  exact (log_le_iff_le_exp (mass_pos P hP Z n _ (mem_outcomes Z n _ hl))).2 (h _)

/-- Cross entropy dominates entropy when both laws have a common finite
containing set and every possible observation for the first is possible
for the second. -/
theorem entropy_le_cross (Z : List A → X) (Y : List B → X) (n : ℕ)
    (hQ : ∀ b, 0 < Q.val b) (h : outcomes Z n ⊆ outcomes Y n) :
    entropy P Z n ≤ P.E n (fun l => -log (mass Q Y n (Z l))) := by
  have hp (x : X) (hx : 0 < mass P Z n x) : 0 < mass Q Y n x := by
    apply mass_pos Q hQ
    apply h
    exact by_contra fun h0 => hx.ne' (mass_eq_zero P _ _ _ h0)
  have hd := divergence_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _) hp
    (sum_mass P Z n h) (sum_mass Q Y n (Subset.refl _))
  rw [← sub_nonneg, ← entropy_sum P Z n h,
    ← sum_mass_eq P Z n h (fun x => -log (mass Q Y n x)), ← sum_sub_distrib]
  refine hd.trans_eq ?_
  exact sum_congr rfl fun _ _ => by ring

theorem entropy_joint (hP : ∀ a, 0 < P.val a) (hQ : ∀ b, 0 < Q.val b)
    (Z : List (A × B) → X) (n : ℕ) :
    P.E n (fun l => entropy Q (fun r => Z (l.zip r)) n) ≤ entropy (joint P Q) Z n := by
  unfold entropy
  rw [joint_mean]
  apply P.mono
  intro l hl
  apply entropy_le_cross Q (joint P Q) (fun r => Z (l.zip r)) Z n (joint_pos P Q hP hQ)
  intro x hx
  obtain ⟨r,_,rfl⟩ := mem_image.mp hx
  exact mem_outcomes _ _ _ (by simp [hl])

end LiouvilleProblem.Boundary
