import IET35.TowerDefs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A charge for all cuts landing in a set, and a simultaneous Markov bound. -/
set_option autoImplicit false
noncomputable section
namespace IET35.Tower
open Finset
open scoped Classical

variable {ρ : Action}

def charge (B : Book ρ) (W : Finset Word) (A : Set Point) : ℝ :=
  ∑ w ∈ W, (((B.cuts w).filter fun x => x ∈ A).card : ℝ)

theorem charge_nonneg (B : Book ρ) (W : Finset Word) (A : Set Point) :
    0 ≤ charge B W A := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem charge_biUnion {α : Type*} (B : Book ρ) (W : Finset Word)
    (s : Finset α) (A : α → Set Point) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    charge B W (⋃ a ∈ s, A a) = ∑ a ∈ s, charge B W (A a) := by
  unfold charge
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro w _
  let P := fun i => (B.cuts w).filter fun x => x ∈ A i
  have he : ((B.cuts w).filter fun x => x ∈ ⋃ a ∈ s, A a) = s.biUnion P := by
    ext x
    simp only [mem_filter, Set.mem_iUnion, exists_prop, mem_biUnion, P]
    constructor
    · rintro ⟨hx, a, ha, hxa⟩
      exact ⟨a, ha, hx, hxa⟩
    · rintro ⟨a, ha, hx, hxa⟩
      exact ⟨hx, a, ha, hxa⟩
  have hp : Set.PairwiseDisjoint (↑s : Set α) P := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (hd i j hij) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [he, card_biUnion hp, Nat.cast_sum]

theorem charge_iUnion {α : Type*} [Fintype α] (B : Book ρ) (W : Finset Word)
    (A : α → Set Point) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    charge B W (⋃ a, A a) = ∑ a, charge B W (A a) := by
  simpa using charge_biUnion B W univ A hd

theorem charge_total (B : Book ρ) (W : Finset Word) {N : ℕ} (hN : 0 < N)
    (hW : ∀ w ∈ W, wl w ≤ N) (A : Set Point) :
    charge B W A ≤ 2 * B.C * N * W.card := by
  unfold charge
  calc
    _ ≤ ∑ _w ∈ W, (2 * (B.C : ℝ) * N) := by
      apply sum_le_sum
      intro w hw
      have hn : ((B.cuts w).filter fun x => x ∈ A).card ≤ 2 * B.C * N := by
        refine (card_filter_le _ _).trans ((B.size w).trans ?_)
        rw [mul_comm 2, mul_assoc]
        exact Nat.mul_le_mul_left _ (by have := hW w hw; omega)
      exact_mod_cast hn
    _ = _ := by simp [mul_comm]

/-- At least half the supplied words have both the requested cut bounds. -/
theorem markov_two (B : Book ρ) (W : Finset Word) {t N : ℕ}
    (ht : 0 < t) (hN : 0 < N) (hW : W.card = 2^N)
    {X Y : Set Point}
    (hX : charge B W X * (t : ℝ)^5 ≤ 80 * B.C * N * W.card)
    (hY : charge B W Y * (t : ℝ) ≤ 80 * B.C * N * W.card) :
    ∃ V ⊆ W, 2^(N-1) ≤ V.card ∧ ∀ w ∈ V,
      ((B.cuts w).filter fun x => x ∈ X).card ≤ 320*B.C*N/t^5 ∧
      ((B.cuts w).filter fun x => x ∈ Y).card ≤ 320*B.C*N/t := by
  let a := fun w => ((B.cuts w).filter fun x => x ∈ X).card
  let b := fun w => ((B.cuts w).filter fun x => x ∈ Y).card
  let Q := 320*B.C*N
  let V := W.filter fun w => a w ≤ Q/t^5 ∧ b w ≤ Q/t
  have hv : V ⊆ W := filter_subset ..
  refine ⟨V, hv, ?_, fun _ hw => (mem_filter.mp hw).2⟩
  have hQ : 0 < Q := by
    have := B.Cpos
    unfold Q
    positivity
  have hbad (w : Word) (hw : w ∈ W \ V) : Q ≤ a w * t^5 + b w * t := by
    by_contra! h
    apply (mem_sdiff.mp hw).2
    exact mem_filter.mpr ⟨(mem_sdiff.mp hw).1,
      (Nat.le_div_iff_mul_le (by positivity : 0 < t^5)).mpr (by omega),
      (Nat.le_div_iff_mul_le ht).mpr (by omega)⟩
  have hs : ((W \ V).card : ℝ) * Q ≤
      charge B W X * (t : ℝ)^5 + charge B W Y * (t : ℝ) := by
    calc
      _ = ∑ _w ∈ W \ V, (Q : ℝ) := by simp
      _ ≤ ∑ w ∈ W \ V, ((a w : ℝ) * (t : ℝ)^5 + (b w : ℝ) * t) := by
        apply sum_le_sum
        intro w hw
        exact_mod_cast hbad w hw
      _ ≤ ∑ w ∈ W, ((a w : ℝ) * (t : ℝ)^5 + (b w : ℝ) * t) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul]; rfl
  have hhalf : 2 * (W \ V).card ≤ W.card := by
    have haux : 2 * ((W \ V).card : ℝ) * Q ≤ (W.card : ℝ) * Q := by
      unfold Q at hs ⊢
      push_cast at hs ⊢
      linarith
    have haux' := le_of_mul_le_mul_right haux (Nat.cast_pos.mpr hQ)
    exact_mod_cast haux'
  have h2 : 2^(N-1)*2 = W.card := by
    rw [hW, ← pow_succ, Nat.sub_add_cancel hN]
  rw [card_sdiff_of_subset hv] at hhalf
  omega

end IET35.Tower
