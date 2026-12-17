import RankTest.Letters

/-! The parity detector with independent tags. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Bank
open Classical RankTest

abbrev Pos (N : ℕ) := Bool × Tag N
abbrev H (N : ℕ) := Pos N → F

variable {N : ℕ} {k : Type}

/-- A tick has zero flip. The other letters toggle a single bit. -/
def flip (a : Letter N k) : H N :=
  if tick a then 0 else Pi.single a.1.2 1

def parity (l : List (Letter N k)) : H N := (l.map flip).sum

def score (x : H N) : ℤ :=
  ∑ i : Pos N, if x i = 0 then 0 else sign i.1

def passes (x : H N) : Prop := (N : ℤ) ≤ score x

@[simp] theorem parity_nil : parity ([] : List (Letter N k)) = 0 := rfl
@[simp] theorem parity_cons (a : Letter N k) (l : List (Letter N k)) :
    parity (a::l) = flip a + parity l := by simp [parity]
@[simp] theorem parity_append (l u : List (Letter N k)) :
    parity (l ++ u) = parity l + parity u := by simp [parity]
@[simp] theorem parity_reverse (l : List (Letter N k)) :
    parity l.reverse = parity l := by simp [parity, List.map_reverse]

theorem zero_rejected (hN : 0 < N) : ¬ passes (0 : H N) := by
  simp [passes, score, hN.ne']

theorem parity_clear (l : List (Letter N k)) (i : Pos N)
    (hi : i.2 ∉ l.map tag) : parity l i = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    have hne : i ≠ a.1.2 := fun h => hi.1 (congrArg Prod.snd h)
    rw [parity_cons, Pi.add_apply, ih hi.2, add_zero]
    unfold flip
    split
    · rfl
    · exact Pi.single_eq_of_ne hne _


theorem score_single (x : H N) (i : Pos N) (hi : x i = 0) :
    score (Pi.single i 1 + x : H N) = sign i.1 + score x := by
  unfold score
  have he : (∑ j : Pos N, if i = j then sign j.1 else 0) = sign i.1 := by
    simp
  conv_rhs => lhs; rw [← he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : i = j
  · subst j
    simp [hi]
  · simp [hj]

theorem score_eq (l : List (Letter N k)) (h : (l.map tag).Nodup) :
    score (parity l) = (l.map step).sum := by
  induction l with
  | nil => simp [score]
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [parity_cons, List.map_cons, List.sum_cons, ← ih h.2]
    unfold flip step
    by_cases ht : tick a = true
    · simp [ht]
    · simp only [ht]
      exact score_single _ _ (parity_clear l a.1.2 h.1)


variable [Fintype k] [Nonempty k]

theorem collision_bound (N : ℕ) (k : Type) [Fintype k] [Nonempty k] (b : Bool) (n : ℕ) :
    (law N k b).prob n (fun l => ¬ (l.map tag).Nodup) ≤ n^2 * ((2 : ℝ)^N)⁻¹ := by
  let P := law N k b
  induction n with
  | zero => simp [Law.prob, Law.zero, bit]
  | succ n ih =>
    let q (l : List (Letter N k)) := ¬ (l.map tag).Nodup
    let d := ((2 : ℝ)^N)⁻¹
    change P.prob (n+1) q ≤ _
    rw [Law.prob, Law.cons']
    have h1 : P.E n (fun l => ∑ a, P.val a * bit (q (a::l))) ≤
        P.E n (fun l => bit (q l) + n * d) := by
      apply P.mono
      intro l hl
      let s := (l.map tag).toFinset
      have hc : (s.card : ℝ) ≤ n := by
        exact_mod_cast ((l.map tag).toFinset_card_le.trans_eq (by simp [hl]) : s.card ≤ n)
      calc
        _ ≤ ∑ a, P.val a * (bit (q l) + bit (tag a ∈ s)) := by
          apply Finset.sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (P.nonneg a)
          apply bit_or
          simp only [q, s, List.map_cons, List.nodup_cons, List.mem_toFinset]
          tauto
        _ = bit (q l) + s.card * d := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, P.norm, one_mul, avg_tag k b s]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by unfold d; positivity))
    refine h1.trans ?_
    rw [Law.add, Law.const]
    change P.prob n q + (n : ℝ) * d ≤ ((↑(n+1 : ℕ)) : ℝ)^2 * d
    rw [Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    change (n : ℝ)^2 * d + n * d ≤ ((n : ℝ) + 1)^2 * d
    have hd : 0 < d := by unfold d; positivity
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le]

end LiouvilleProblem.Bank
