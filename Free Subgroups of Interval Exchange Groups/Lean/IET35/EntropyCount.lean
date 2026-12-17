import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Problem
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds

set_option autoImplicit false
namespace IET35.Entropy

theorem choose_bound (m n q : ℕ) (hn : n ≤ m * q) :
    n.choose m ≤ (4 * q)^m := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ n ^ m := Nat.descFactorial_le_pow _ _
    _ ≤ (m * q) ^ m := Nat.pow_le_pow_left hn _
    _ = m ^ m * q ^ m := Nat.mul_pow _ _ _
    _ ≤ (2 * m).descFactorial m * q ^ m := by
      apply Nat.mul_le_mul_right
      exact (Nat.pow_le_pow_left (by omega : m ≤ 2*m + 1 - m) m).trans
        (Nat.pow_sub_le_descFactorial _ _)
    _ ≤ m.factorial * 2^(2*m) * q^m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..))
    _ = _ := by rw [Nat.pow_mul, Nat.mul_pow, Nat.mul_assoc]

variable {α : Type*} {m q : ℕ}

def pad (s : Multiset α) (h : s.card ≤ m) : Sym (Option α) m :=
  Sym.mk (s.map some + Multiset.replicate (m-s.card) none)
    (by rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega)

def unpad (s : Sym (Option α) m) : Multiset α := s.val.filterMap id

@[simp] theorem unpad_pad (s : Multiset α) (h : s.card ≤ m) : unpad (pad s h) = s := by
  have he (n : ℕ) : (Multiset.replicate n (none : Option α)).filterMap id = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simpa [Multiset.replicate_succ, Multiset.filterMap_cons] using ih
  simp [unpad, pad, Multiset.filterMap_map, he]

theorem pad_inj {s t : Multiset α} {hs : s.card ≤ m} {ht : t.card ≤ m}
    (h : pad s hs = pad t ht) : s = t := by
  simpa using congrArg unpad h

theorem card_pad_le [Fintype α] [DecidableEq α] (h : Fintype.card α + m ≤ m*q) :
    Fintype.card (Sym (Option α) m) ≤ (4 * q)^m := by
  rw [Sym.card_sym_eq_choose, Fintype.card_option]
  exact choose_bound _ _ _ (by omega)

theorem card_pad_le_small [Fintype α] [DecidableEq α] :
    Fintype.card (Sym (Option α) m) ≤ (Fintype.card α + 1)^m := by
  rw [Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card α + 1 + m - 1 = Fintype.card α + m by omega]
  exact Nat.choose_add_le_add_one_pow _ _

end IET35.Entropy

namespace IET35.Entropy

noncomputable section

open Classical

variable {κ γ : Type} {m q : ℕ}

abbrev Cell (κ : Type) := κ × ℝ × ℝ

def unionCells (s : Finset (Cell κ)) (j : κ) : Set Point :=
  {x | ∃ a ∈ s, a.1 = j ∧ a.2.1 ≤ x.val ∧ x.val < a.2.2}

def codeEnd (Q : ℝ → γ) (s : Finset (Cell κ)) (hs : s.card ≤ m)
    (z : Cell κ → ℝ) : Sym (Option (κ × γ)) m :=
  pad (s.val.map fun p => (p.1, Q (z p))) (by simpa using hs)

def countEnd (r : γ → ℝ) (j : κ) (x : Point) (S : Sym (Option (κ × γ)) m) : ℕ :=
  (unpad S).countP (fun z => z.1 = j ∧ x.val < r z.2)

theorem countEnd_codeEnd {Q : ℝ → γ} {r : γ → ℝ} {j : κ} {x : Point}
    {s : Finset (Cell κ)} {hs : s.card ≤ m} {z : Cell κ → ℝ}
    (hx : ∀ a ∈ s, x.val < r (Q (z a)) ↔ x.val < z a) :
    countEnd r j x (codeEnd Q s hs z) =
      (s.filter fun p => p.1 = j ∧ x.val < z p).card := by
  unfold countEnd codeEnd
  rw [unpad_pad, Multiset.countP_map]
  exact congrArg Finset.card (Finset.filter_congr fun a ha => and_congr_right' (hx a ha))

def codeCell (Q : ℝ → γ) (s : Finset (Cell κ)) (hs : s.card ≤ m) :=
  (codeEnd Q s hs (·.2.1), codeEnd Q s hs (·.2.2))

abbrev CellCode (κ γ : Type) (m : ℕ) :=
  Sym (Option (κ × γ)) m × Sym (Option (κ × γ)) m

def decode (r : γ → ℝ) (S : CellCode κ γ m) (j : κ) : Set Point :=
  {x | countEnd r j x S.1 < countEnd r j x S.2}

theorem mem_decode {Q : ℝ → γ} {r : γ → ℝ} {j : κ} {x : Point}
    {s : Finset (Cell κ)} {hs : s.card ≤ m}
    (hp : ∀ p ∈ s, p.2.1 ≤ p.2.2)
    (hl : ∀ p ∈ s, x.val < r (Q p.2.1) ↔ x.val < p.2.1)
    (hr : ∀ p ∈ s, x.val < r (Q p.2.2) ↔ x.val < p.2.2) :
    x ∈ decode r (codeCell Q s hs) j ↔ x ∈ unionCells s j := by
  change countEnd _ _ _ (codeEnd Q s hs (·.2.1)) <
    countEnd _ _ _ (codeEnd Q s hs (·.2.2)) ↔ _
  rw [countEnd_codeEnd (z := (·.2.1)) hl, countEnd_codeEnd (z := (·.2.2)) hr]
  constructor
  · intro h
    obtain ⟨p, h₁, h₂⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    obtain ⟨hps, hj, hxr⟩ := Finset.mem_filter.mp h₁
    exact ⟨p, hps, hj, le_of_not_gt (fun h => h₂ (Finset.mem_filter.mpr ⟨hps, hj, h⟩)), hxr⟩
  · rintro ⟨p, hps, hj, hxl, hxr⟩
    apply Finset.card_lt_card
    constructor
    · intro a ha
      obtain ⟨has, haj, hxa⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨has, haj, hxa.trans_le (hp a has)⟩
    · intro h
      have h' := h (Finset.mem_filter.mpr ⟨hps, hj, hxr⟩)
      exact not_lt_of_ge hxl (Finset.mem_filter.mp h').2.2

end

end IET35.Entropy

namespace IET35.Entropy

open Finset
variable {α β κ γ : Type} {m q p : ℕ}

/-- Exact records are single multisets on a polynomial-sized alphabet.
Rounded records are two multisets of tagged endpoint bins. -/
abbrev Records (α κ γ : Type) (p m : ℕ) :=
  Sym (Option α) p × CellCode κ γ m

theorem records_bound [Fintype α] [Fintype κ] [Fintype γ]
    [DecidableEq α] [DecidableEq κ] [DecidableEq γ]
    (h : Fintype.card κ * Fintype.card γ + m ≤ m*q) :
    Fintype.card (Records α κ γ p m) ≤
      (Fintype.card α + 1)^p * ((4*q)^m * (4*q)^m) := by
  rw [Fintype.card_prod, Fintype.card_prod]
  have hb := card_pad_le (α := κ × γ) (m := m) (q := q) (by simpa using h)
  exact Nat.mul_le_mul card_pad_le_small (Nat.mul_le_mul hb hb)

theorem popular [Fintype α] [Fintype β] (f : α → β) (n : ℕ)
    (h : Fintype.card β * n < Fintype.card α) :
    ∃ a₀ : α, ∃ t : Finset α, n < t.card ∧ ∀ a ∈ t, f a = f a₀ := by
  classical
  have hp : ∃ b : β, n < (univ.filter fun a => f a = b).card := by
    by_contra! h'
    apply Nat.not_le_of_lt h
    calc
      Fintype.card α = ∑ b : β, (univ.filter fun a => f a = b).card :=
        card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
          (fun _ _ => mem_univ _)
      _ ≤ ∑ _b : β, n := sum_le_sum fun b _ => h' b
      _ = Fintype.card β * n := by simp
  obtain ⟨b, hb⟩ := hp
  obtain ⟨a₀, ha₀⟩ := card_pos.mp ((Nat.zero_le n).trans_lt hb)
  exact ⟨a₀, _, hb, fun _ ha => (mem_filter.mp ha).2.trans (mem_filter.mp ha₀).2.symm⟩

end IET35.Entropy
