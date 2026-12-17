import RankTest.Growth

/-! Ticks sampled on a deterministic time grid force increasing column degree. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Bank
open Classical Exterior
attribute [local instance] indexOrder orderDec
variable {N : ℕ} {k : Type}
def spacing (N : ℕ) : ℕ := 16*N + 1

def hit (i : ℕ) (l : List (Letter N k)) : ℕ :=
  if ∃ c u, l.drop i = c::u ∧ tick c = true then 1 else 0

def count (r : ℕ) (l : List (Letter N k)) : ℕ :=
  ∑ j ∈ Finset.range r, hit (j*spacing N) l

theorem count_le (r : ℕ) (l : List (Letter N k)) : count r l ≤ r := by
  unfold count
  exact (Finset.sum_le_sum (f := fun j => hit (j*spacing N) l) (g := fun _ => 1)
    (s := Finset.range r) (by intros; unfold hit; split <;> omega)).trans_eq (by simp)

theorem count_take (r : ℕ) (l : List (Letter N k)) :
    count r (l.take (r*spacing N)) = count r l := by
  unfold count
  apply Finset.sum_congr rfl
  intro j hj
  have h : j*spacing N < r*spacing N := Nat.mul_lt_mul_of_pos_right
    (Finset.mem_range.mp hj) (by unfold spacing; omega)
  unfold hit
  rw [List.drop_take]
  generalize l.drop (j*spacing N) = v
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.sub_pos_of_lt h))
  rw [ht]
  cases v <;> simp

theorem count_height [Field k] (r : ℕ) (l : List (Letter N k)) (h : grows l)
    (hlen : r*spacing N ≤ l.length) : count r l ≤ height l := by
  induction r generalizing l with
  | zero => simp [count]
  | succ r ih =>
    have hsm : r*spacing N ≤ l.length := by
      rw [Nat.succ_mul] at hlen
      omega
    rw [count, Finset.sum_range_succ]
    change count r l + hit (r*spacing N) l ≤ _
    unfold hit
    split
    next hx =>
      obtain ⟨c,u,hcu,ht⟩ := hx
      let a := l.take (r*spacing N)
      have hl : l = a ++ c::u := by rw [← hcu]; exact (List.take_append_drop _ _).symm
      have ha : a.length = r*spacing N := by simp [a, Nat.min_eq_left hsm]
      have hu : 16*N ≤ u.length := by
        rw [hl, List.length_append, ha, List.length_cons, Nat.succ_mul] at hlen
        unfold spacing at hlen
        omega
      have hg : grows a := by
        intro x y z he
        exact h x y (z ++ c::u) (by simp [hl, he])
      have hh : height a < height (a ++ c::u) := by
        by_contra! hx
        exact h a (c::u) [] (by simpa using hl) ⟨hu,ht,hx⟩
      rw [← hl] at hh
      rw [← count_take r l]
      exact Nat.succ_le_of_lt ((ih a hg ha.ge).trans_lt hh)
    · rw [add_zero]
      exact ih l h hsm


variable (N : ℕ) (k : Type) [Fintype k] [Nonempty k]

theorem hit_avg (i n : ℕ) (hi : i < n) :
    (law N k true).E n (fun l => (hit i l : ℝ)) = 1/2 := by
  obtain ⟨m, hm⟩ : ∃ m, n = i + (m+1) := ⟨n-i-1, by omega⟩
  let P := law N k true
  rw [hm, Law.split]
  conv_rhs => rw [← P.const i (1/2)]
  apply Law.congr
  intro l hl
  rw [Law.cons, ← tick_avg N k true]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Eq.trans _ (P.const m (bit (tick a = true)))
  apply Law.congr
  intro u _
  rw [hit, ← hl, List.drop_left]
  by_cases ht : tick a = true <;> simp [ht, bit]

theorem count_avg (r n : ℕ) (hn : r*spacing N ≤ n) :
    (law N k true).E n (fun l => (count r l : ℝ)) = r/2 := by
  simp only [count, Nat.cast_sum]
  rw [Law.sum _ n _ (fun j l => (hit (j*spacing N) l : ℝ))]
  have h (j : ℕ) (hj : j ∈ Finset.range r) : j*spacing N < n :=
    (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj) (by unfold spacing; omega)).trans_le hn
  rw [Finset.sum_congr rfl (fun j hj => hit_avg N k (j*spacing N) n (h j hj))]
  simp [div_eq_mul_inv]


theorem forced [Field k] (r n : ℕ) (hn : r*spacing N ≤ n)
    (hbad : (law N k true).prob n (fun l => ¬ grows l) ≤ 1/4) :
    (r:ℝ)/4 ≤ (law N k true).E n (fun l => (maxDeg (prod l) : ℝ)) := by
  let P := law N k true
  have h : P.E n (fun l => (count r l : ℝ)) ≤
      P.E n (fun l => (maxDeg (prod l) : ℝ) + r * bit (¬ grows l)) := by
    apply P.mono
    intro l hl
    by_cases hg : grows l
    · rw [show bit (¬ grows l) = 0 by simp [bit, hg], mul_zero, add_zero]
      exact_mod_cast (count_height r l hg (by omega)).trans (height_le l)
    · rw [show bit (¬ grows l) = 1 by simp [bit, hg], mul_one]
      exact (show (count r l : ℝ) ≤ (r : ℝ) by exact_mod_cast count_le r l).trans
        (le_add_of_nonneg_left (by positivity))
  rw [count_avg N k r n hn, Law.add, Law.mul] at h
  unfold Law.prob at hbad
  dsimp only [P] at h
  linarith only [h, mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (α := ℝ) r)]

end LiouvilleProblem.Bank
