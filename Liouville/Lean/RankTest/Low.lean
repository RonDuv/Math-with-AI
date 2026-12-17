import RankTest.Gate
import RankTest.Tails

/-! On the low-bias law a matrix can gain at most one degree unless
some time interval has passed the parity threshold. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Bank
open Polynomial Matrix Classical Exterior

attribute [local instance] indexOrder orderDec
variable {N : ℕ} {k : Type} [Field k]

def safe (l : List (Letter N k)) : Prop :=
  ∀ a b c, l = a ++ b ++ c → ¬ passes (parity b)

omit [Field k] in
theorem safe_reverse (l : List (Letter N k)) (h : safe l) : safe l.reverse := by
  intro a b c he
  have hr := congrArg List.reverse he
  simp only [List.reverse_reverse, List.reverse_append] at hr
  have hb := h c.reverse b.reverse a.reverse (by simpa [List.append_assoc] using hr)
  simpa using hb

omit [Field k] in
theorem safe_left (l u : List (Letter N k)) (h : safe (l++u)) : safe l := by
  intro a b c he
  exact h a b (c++u) (by simp [he])

theorem constant_suffix (l : List (Letter N k)) (i j : H N)
    (h : ∀ p s, l = p ++ s → ¬ passes (parity s + j)) :
    (prod l i j).natDegree = 0 := by
  induction l using List.reverseRecOn generalizing j with
  | nil =>
    rw [prod_nil, Matrix.one_apply]
    split <;> simp
  | append_singleton l a ih =>
    rw [prod_append, prod_single]
    have hr : (prod l i (flip a + j)).natDegree = 0 := by
      apply ih
      intro p s he
      have ht := h p (s++[a]) (by rw [he, List.append_assoc])
      simpa [add_assoc] using ht
    unfold gate
    split
    next ha =>
      have hz := h (l ++ [a]) [] (by simp)
      simp only [parity_nil, zero_add] at hz
      rw [shear_mul]
      simpa [flip, ha, hz] using hr
    · rw [move_mul]
      exact hr


theorem safe_entry (l : List (Letter N k)) (h : safe l) (i j : H N) :
    (prod l i j).natDegree ≤ 1 := by
  induction l using List.reverseRecOn generalizing j with
  | nil =>
    rw [prod_nil, Matrix.one_apply]
    split <;> simp
  | append_singleton l a ih =>
    rw [prod_append, prod_single]
    have hs := safe_left _ _ h
    unfold gate
    split
    · rw [shear_mul]
      apply natDegree_add_le_of_degree_le (ih hs _)
      split
      · have hc : (prod l i 0).natDegree = 0 := by
          apply constant_suffix
          intro p s he
          rw [add_zero]
          exact hs p s [] (by simpa using he)
        exact natDegree_mul_le.trans (by
          rw [hc, zero_add]
          exact natDegree_mul_le.trans (by simp))
      · simp
    · rw [move_mul]
      exact ih hs _

theorem safe_low (l : List (Letter N k)) (h : safe l) :
    maxDeg (prod l) ≤ 1 ∧ maxDeg (prod l.reverse) ≤ 1 := by
  simp only [maxDeg, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  exact ⟨safe_entry l h, safe_entry _ (safe_reverse l h)⟩

theorem unsafe_prob (N : ℕ) (k : Type) [Field k] [Fintype k] (n : ℕ) :
    (law N k false).prob n (fun l => ¬ safe l) ≤ (n+1 : ℝ)^2 * err N n := by
  apply Law.interval _ _ (fun _ l => passes (parity l)) _ (by unfold err; positivity)
  · intro _ j hj
    apply (low_tail N k j).trans
    unfold err
    gcongr
  · intro l _ h
    unfold safe at h
    push Not at h
    exact h

