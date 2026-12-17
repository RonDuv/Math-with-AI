import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The finite union bound for choosing groups of independent tiles.
Every comparison in this file is a comparison of natural cardinalities. -/

set_option autoImplicit false
open scoped Classical
open Finset

namespace SlowGrowth.Sampling

private theorem weighted_union {ι Y : Type} [DecidableEq Y]
    (s : Finset ι) (t : ι → Finset Y) (c d : ℕ)
    (h : ∀ i ∈ s, c * (t i).card ≤ d) :
    c * (s.biUnion t).card ≤ s.card * d := by
  calc
    c * (s.biUnion t).card ≤ c * ∑ i ∈ s, (t i).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ s, c * (t i).card := Finset.mul_sum ..
    _ ≤ ∑ _i ∈ s, d := Finset.sum_le_sum h
    _ = _ := by simp

variable {A X : Type} [Fintype X]

/-- Masks that fail the prescribed cost threshold on a word. -/
private noncomputable def failures (τ : X → List A → ℕ) (E : ℕ) (w : List A) : Finset X :=
  univ.filter (fun x => ¬ τ x w ≤ E)

/-- Every choice in the block fails the test. -/
private noncomputable def misses (S : Finset X) (L : ℕ) : Finset (Fin L → X) :=
  Fintype.piFinset (fun _ => S)

/-- Every block in a fixed set of indices fails. -/
private noncomputable def event {M : ℕ} (S : Finset X) (L : ℕ) (J : Finset (Fin M)) :
    Finset (Fin M → Fin L → X) :=
  Fintype.piFinset (fun j => if j ∈ J then misses S L else univ)

private theorem event_size {M : ℕ} (S : Finset X) (L : ℕ) (J : Finset (Fin M))
    (hS : 2 * S.card ≤ Fintype.card X) :
    (2 ^ L) ^ J.card * (event S L J).card ≤ Fintype.card (Fin M → Fin L → X) := by
  have hL : 2 ^ L * (misses S L).card ≤ Fintype.card (Fin L → X) := by
    simp only [misses, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fun]
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hS _
  have he : (2 ^ L) ^ J.card = ∏ j : Fin M, if j ∈ J then 2 ^ L else (1 : ℕ) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [he, event, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _j : Fin M, Fintype.card (Fin L → X) := by
      apply Finset.prod_le_prod
      intro j _
      by_cases hj : j ∈ J
      · simpa only [ite_eq_left hj] using hL
      · simp [hj]
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun]

private theorem failures_small (τ : X → List A → ℕ) (E : ℕ) (w : List A)
    (hw : Fintype.card X ≤ 2 * (univ.filter (fun x => τ x w ≤ E)).card) :
    2 * (failures τ E w).card ≤ Fintype.card X := by
  have ht := Finset.card_filter_add_card_filter_not (s := univ) (fun x => τ x w ≤ E)
  rw [Finset.card_univ] at ht
  unfold failures
  omega

/-- Some word of a given length has at least that many failed blocks. -/
private noncomputable def exceptional [Fintype A] (τ : X → List A → ℕ)
    (E M L n : ℕ) : Finset (Fin M → Fin L → X) :=
  (univ : Finset (Fin n → A)).biUnion fun w =>
    ((univ : Finset (Fin M)).powersetCard n).biUnion fun J =>
      event (failures τ E (List.ofFn w)) L J

private theorem exceptional_count [Fintype A] (τ : X → List A → ℕ)
    (E M L n : ℕ) (hn : n ≤ M)
    (hτ : ∀ w : List A, w.length ≤ M →
      Fintype.card X ≤ 2 * (univ.filter (fun x => τ x w ≤ E)).card) :
    (2 ^ L) ^ n * (exceptional τ E M L n).card ≤
      (Fintype.card A * M) ^ n * Fintype.card (Fin M → Fin L → X) := by
  have hh := weighted_union (univ : Finset (Fin n → A))
      (fun w => ((univ : Finset (Fin M)).powersetCard n).biUnion fun J =>
        event (failures τ E (List.ofFn w)) L J)
      ((2 ^ L) ^ n) ((M.choose n) * Fintype.card (Fin M → Fin L → X))
  have hs : ∀ w : Fin n → A, (2 ^ L) ^ n *
      (((univ : Finset (Fin M)).powersetCard n).biUnion fun J =>
        event (failures τ E (List.ofFn w)) L J).card ≤
      M.choose n * Fintype.card (Fin M → Fin L → X) := by
    intro w
    have hcard : ((univ : Finset (Fin M)).powersetCard n).card = M.choose n := by simp
    rw [← hcard]
    apply weighted_union
    intro J hJ
    have he := (mem_powersetCard.mp hJ).2
    have hf := failures_small τ E (List.ofFn w) (hτ _ (by simpa using hn))
    simpa only [he] using event_size _ L J hf
  refine (hh (fun w _ => hs w)).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

private theorem exceptional_fraction [Fintype A] (τ : X → List A → ℕ)
    (E M L n : ℕ) (hn : n ≤ M) (hn' : 0 < n)
    (hL : (2 * M) * (Fintype.card A * M) ≤ 2 ^ L)
    (hτ : ∀ w : List A, w.length ≤ M →
      Fintype.card X ≤ 2 * (univ.filter (fun x => τ x w ≤ E)).card) :
    2 * M * (exceptional τ E M L n).card ≤ Fintype.card (Fin M → Fin L → X) := by
  have hc : 2 * M * (Fintype.card A * M) ^ n ≤ (2 ^ L) ^ n := by
    refine le_trans ?_ (Nat.pow_le_pow_left hL n)
    rw [mul_pow (2*M) (Fintype.card A * M)]
    exact Nat.mul_le_mul_right _ (Nat.le_pow hn')
  apply Nat.le_of_mul_le_mul_left (c := (2 ^ L) ^ n) _ (Nat.pow_pos (Nat.pow_pos (by decide)))
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left (2*M) (exceptional_count τ E M L n hn hτ)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

/-- A single sampling works for all positive word lengths up to M at once. -/
theorem choose_blocks [Fintype A] [Nonempty X] (τ : X → List A → ℕ)
    (E M L : ℕ) (hM : 0 < M)
    (hL : (2 * M) * (Fintype.card A * M) ≤ 2 ^ L)
    (hτ : ∀ w : List A, w.length ≤ M →
      Fintype.card X ≤ 2 * (univ.filter (fun x => τ x w ≤ E)).card) :
    ∃ f : Fin M → Fin L → X, ∀ w : List A, w.length ≤ M →
      (univ.filter (fun j => ∀ l, ¬ τ (f j l) w ≤ E)).card ≤ w.length ∨ w.length = 0 := by
  let S := (range M).biUnion fun m => exceptional τ E M L (m+1)
  have h : 2 * M * S.card ≤ M * Fintype.card (Fin M → Fin L → X) := by
    have hh := weighted_union (range M) (fun m => exceptional τ E M L (m+1))
      (2 * M) (Fintype.card (Fin M → Fin L → X))
      (fun m hm => exceptional_fraction τ E M L (m+1) (mem_range.mp hm) (Nat.succ_pos _) hL hτ)
    simpa only [Finset.card_range] using hh
  have hs : S.card < (univ : Finset (Fin M → Fin L → X)).card := by
    rw [Finset.card_univ]
    rw [mul_comm 2 M, mul_assoc] at h
    have h' := Nat.le_of_mul_le_mul_left h hM
    have hpos := Fintype.card_pos (α := Fin M → Fin L → X)
    omega
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  refine ⟨f, ?_⟩
  intro w hw
  by_cases hzero : w.length = 0
  · exact Or.inr hzero
  left
  by_contra hbad
  replace hbad := Nat.lt_of_not_ge hbad
  obtain ⟨J, hJ, hsize⟩ := Finset.exists_subset_card_eq hbad.le
  apply hf
  refine Finset.mem_biUnion.mpr ⟨w.length - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ w.length)]
  unfold exceptional
  refine Finset.mem_biUnion.mpr ⟨w.get, mem_univ _, ?_⟩
  rw [List.ofFn_get]
  refine Finset.mem_biUnion.mpr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hsize⟩, ?_⟩
  apply Fintype.mem_piFinset.mpr
  intro j
  by_cases hj : j ∈ J
  · rw [ite_eq_left hj]
    apply Fintype.mem_piFinset.mpr
    intro l
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hJ hj)).2 l⟩
  · rw [ite_eq_right hj]
    exact mem_univ _

end SlowGrowth.Sampling
