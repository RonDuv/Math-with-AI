import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
A shared finite ordering for sliding windows. A color of multiplicity m contributes
the first m distinct labels of that color. Consecutive windows of length L both
embed in the same (L+1)-label set and each misses just one of its labels.
-/

set_option autoImplicit false
noncomputable section

namespace IET35.Tower
open Finset

section Ranking
variable {α : Type*} [Fintype α] [Nonempty α]

abbrev Rank (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

def first (e : Rank α) (s : Finset α) : α :=
  if h : s.Nonempty then Classical.choose (s.exists_min_image e h)
  else Classical.arbitrary α

theorem first_spec (e : Rank α) {s : Finset α} (hs : s.Nonempty) :
    first e s ∈ s ∧ ∀ x ∈ s, e (first e s) ≤ e x := by
  unfold first
  rw [dite_eq_left hs]
  exact Classical.choose_spec (s.exists_min_image e hs)

theorem first_eq_iff (e : Rank α) {s : Finset α} {a : α} (ha : a ∈ s) :
    first e s = a ↔ ∀ x ∈ s, e a ≤ e x := by
  have h := first_spec e (show s.Nonempty from ⟨a, ha⟩)
  constructor
  · intro he
    rw [← he]
    exact h.2
  · intro hh
    exact e.injective (le_antisymm (h.2 a ha) (hh _ h.1))

theorem first_mono (e : Rank α) {s t : Finset α} (hst : s ⊆ t)
    (h : first e t ∈ s) : first e s = first e t :=
  (first_eq_iff e h).mpr fun x hx =>
    (first_spec e (show t.Nonempty from ⟨_, hst h⟩)).2 x (hst hx)

variable [DecidableEq α]

private def swapRank (a b : α) : Rank α ≃ Rank α where
  toFun e := (Equiv.swap a b).trans e
  invFun e := (Equiv.swap a b).trans e
  left_inv e := by ext x; simp [Equiv.swap_apply_self]
  right_inv e := by ext x; simp [Equiv.swap_apply_self]

omit [Fintype α] [Nonempty α] in
private theorem swap_mem {s : Finset α} {a b x : α}
    (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ s) : Equiv.swap a b x ∈ s := by
  rw [Equiv.swap_apply_def]
  split
  · exact hb
  · split
    · exact ha
    · exact hx

private theorem first_swap {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (e : Rank α) :
    first e s = a ↔ first (swapRank a b e) s = b := by
  rw [first_eq_iff e ha, first_eq_iff _ hb]
  change (∀ x ∈ s, e a ≤ e x) ↔
    ∀ x ∈ s, e (Equiv.swap a b b) ≤ e (Equiv.swap a b x)
  rw [Equiv.swap_apply_right]
  constructor
  · exact fun h x hx => h _ (swap_mem ha hb hx)
  · intro h x hx
    simpa only [Equiv.swap_apply_self] using h _ (swap_mem ha hb hx)

private def firstCount (s : Finset α) (a : α) : ℝ :=
  ∑ e : Rank α, if first e s = a then 1 else 0

private theorem firstCount_eq {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) : firstCount s a = firstCount s b := by
  apply Fintype.sum_equiv (swapRank a b)
  intro e
  simp only [first_swap ha hb e]

private theorem firstCount_mul {s : Finset α} {a : α} (ha : a ∈ s) :
    (s.card : ℝ) * firstCount s a = Fintype.card (Rank α) := by
  have hs : s.Nonempty := ⟨a, ha⟩
  calc
    (s.card : ℝ) * firstCount s a = ∑ _b ∈ s, firstCount s a := by simp
    _ = ∑ b ∈ s, firstCount s b := by
      exact sum_congr rfl fun b hb => firstCount_eq ha hb
    _ = Fintype.card (Rank α) := by
      unfold firstCount
      rw [sum_comm]
      have hmem : ∀ e : Rank α, first e s ∈ s := fun e => (first_spec e hs).1
      simp [hmem]

/-- Bound the number of rankings that distinguish two windows, with no division. -/
theorem first_disagreement {s t v : Finset α} (hs : s ⊆ v) (ht : t ⊆ v)
    (hcs : v.card = s.card + 1) (hct : v.card = t.card + 1) :
    (v.card : ℝ) * (∑ e : Rank α, if first e s ≠ first e t then (1 : ℝ) else 0)
      ≤ 2 * Fintype.card (Rank α) := by
  have hvs : (v \ s).card = 1 := by rw [card_sdiff_of_subset hs, hcs]; omega
  have hvt : (v \ t).card = 1 := by rw [card_sdiff_of_subset ht, hct]; omega
  obtain ⟨a, ha⟩ := card_eq_one.mp hvs
  obtain ⟨b, hb⟩ := card_eq_one.mp hvt
  have hav : a ∈ v := (mem_sdiff.mp (show a ∈ v \ s by rw [ha]; simp)).1
  have hbv : b ∈ v := (mem_sdiff.mp (show b ∈ v \ t by rw [hb]; simp)).1
  have hv : v.Nonempty := ⟨a, hav⟩
  have hle : (∑ e : Rank α, if first e s ≠ first e t then (1 : ℝ) else 0)
      ≤ firstCount v a + firstCount v b := by
    unfold firstCount
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro e _
    have hh : first e v ∈ v := (first_spec e hv).1
    by_cases ha' : first e v = a
    · rw [ite_eq_left ha']
      split <;> split <;> norm_num
    by_cases hb' : first e v = b
    · rw [ite_eq_left hb']
      split <;> norm_num
    have h1 : first e v ∈ s := by
      by_contra h
      have hm := mem_sdiff.mpr ⟨hh, h⟩
      rw [ha, mem_singleton] at hm
      exact ha' hm
    have h2 : first e v ∈ t := by
      by_contra h
      have hm := mem_sdiff.mpr ⟨hh, h⟩
      rw [hb, mem_singleton] at hm
      exact hb' hm
    simp [first_mono e hs h1, first_mono e ht h2, ha', hb']
  calc
    _ ≤ (v.card : ℝ) * (firstCount v a + firstCount v b) :=
      mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    _ = 2 * Fintype.card (Rank α) := by
      rw [mul_add, firstCount_mul hav, firstCount_mul hbv, two_mul]

end Ranking

section Windows
variable {β : Type*} [DecidableEq β]

private theorem count_indicator {γ : Type*} (s : Finset γ) (p : γ → Prop)
    [DecidablePred p] : (∑ j ∈ s, if p j then 1 else 0) = (s.filter p).card := by
  rw [← sum_filter]
  simp

def visits (w : ℕ → β) (n : ℕ) (i : β) : ℕ :=
  ∑ j ∈ range n, if w j = i then 1 else 0

theorem visits_eq (w : ℕ → β) (n : ℕ) (i : β) :
    visits w n i = ((range n).filter fun j => w j = i).card :=
  count_indicator _ _

theorem visits_le (w : ℕ → β) (n : ℕ) (i : β) : visits w n i ≤ n := by
  rw [visits_eq]
  exact (card_filter_le _ _).trans (le_of_eq (card_range _))

theorem visits_pos {w : ℕ → β} {n : ℕ} {i : β} (h : 0 < visits w n i) :
    ∃ j < n, w j = i := by
  rw [visits_eq, card_pos] at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, mem_range.mp (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩

variable [Fintype β]

def tokens (L : ℕ) (w : ℕ → β) (n : ℕ) : Finset (β × Fin (L+1)) :=
  univ.filter fun p => p.2.val < visits w n p.1

theorem mem_tokens {L n : ℕ} {w : ℕ → β} {p : β × Fin (L+1)} :
    p ∈ tokens L w n ↔ p.2.val < visits w n p.1 := by
  simp [tokens]

theorem card_tokens {L n : ℕ} (w : ℕ → β) (hn : n ≤ L+1) :
    (tokens L w n).card = n := by
  calc
    _ = ∑ p : β × Fin (L+1), if p.2.val < visits w n p.1 then 1 else 0 := by
      rw [count_indicator]
      rfl
    _ = ∑ i : β, visits w n i := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      rw [count_indicator]
      change #{j : Fin (L+1) | j.val < visits w n i} = visits w n i
      rw [Fin.card_filter_val_lt]
      exact min_eq_right ((visits_le w n i).trans hn)
    _ = n := by
      unfold visits
      rw [sum_comm]
      simp

theorem tokens_subset (L : ℕ) (w : ℕ → β) :
    tokens L w L ⊆ tokens L w (L+1) := by
  intro p hp
  rw [mem_tokens] at hp ⊢
  unfold visits at hp ⊢
  rw [sum_range_succ]
  exact lt_of_lt_of_le hp (Nat.le_add_right _ _)

theorem tokens_shift_subset (L : ℕ) (w : ℕ → β) :
    tokens L (fun j => w (j+1)) L ⊆ tokens L w (L+1) := by
  intro p hp
  rw [mem_tokens] at hp ⊢
  unfold visits at hp ⊢
  rw [sum_range_succ']
  exact lt_of_lt_of_le hp (Nat.le_add_right _ _)

theorem tokens_congr {L n : ℕ} {w w' : ℕ → β} (h : ∀ j < n, w j = w' j) :
    tokens L w n = tokens L w' n := by
  ext p
  simp only [mem_tokens]
  have he : visits w n p.1 = visits w' n p.1 := by
    apply sum_congr rfl
    intro j hj
    rw [h j (mem_range.mp hj)]
  rw [he]

variable [Nonempty β]

abbrev Label (β : Type*) (L : ℕ) := β × Fin (L + 1)

def owner (L : ℕ) (e : Rank (Label β L)) (w : ℕ → β) : Label β L :=
  first e (tokens L w L)

theorem owner_occurs {L : ℕ} (hL : 0 < L) (e : Rank (Label β L)) (w : ℕ → β) :
    ∃ j < L, w j = (owner L e w).1 := by
  have hs : (tokens L w L).Nonempty := by
    rw [← card_pos, card_tokens w (Nat.le_succ _)]
    exact hL
  have h : owner L e w ∈ tokens L w L := (first_spec e hs).1
  exact visits_pos (lt_of_le_of_lt (Nat.zero_le _) (mem_tokens.mp h))

theorem owner_congr {L : ℕ} (e : Rank (Label β L)) {w w' : ℕ → β}
    (h : ∀ j < L, w j = w' j) : owner L e w = owner L e w' := by
  unfold owner
  rw [tokens_congr h]

theorem owner_disagreement (L : ℕ) (w : ℕ → β) :
    ((L+1 : ℕ) : ℝ) *
      (∑ e : Rank (Label β L),
        if owner L e w ≠ owner L e (fun j => w (j+1)) then (1 : ℝ) else 0)
      ≤ 2 * Fintype.card (Rank (Label β L)) := by
  have hfull := card_tokens (L := L) (n := L+1) w le_rfl
  have h := first_disagreement (tokens_subset L w) (tokens_shift_subset L w)
    (by rw [hfull, card_tokens w (Nat.le_succ _)])
    (by rw [hfull, card_tokens _ (Nat.le_succ _)])
  rw [hfull] at h
  exact h

end Windows
end IET35.Tower
