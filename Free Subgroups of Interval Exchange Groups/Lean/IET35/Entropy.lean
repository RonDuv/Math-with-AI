import IET35.EntropyBound
import IET35.EntropyCuts
import IET35.EntropyMean
import IET35.Length

/-! Many positive words with few relevant cuts have the same two records.
Their differences fix one selected part pointwise and nearly preserve all parts. -/

set_option autoImplicit false
noncomputable section
namespace IET35

open Classical Finset

namespace Entropy
variable {α : Type} {ρ : Action} {N m p k : ℕ}

def short (D s : Finset α) (h : s ⊆ D) (hs : s.card ≤ p) :
    Sym (Option ↥D) p :=
  pad (s.val.attach.map fun a => (⟨a.val, h a.property⟩ : D)) (by
    rw [Multiset.card_map]
    exact (Multiset.card_attach (m := s.val)).trans_le hs)

theorem short_read (D s : Finset α) (h : s ⊆ D) (hs : s.card ≤ p) :
    (unpad (short D s h hs)).map Subtype.val = s.val := by
  rw [short, unpad_pad, Multiset.map_map]
  exact Multiset.attach_map_val _

theorem short_inj {D s u : Finset α} {h : s ⊆ D} {h' : u ⊆ D}
    {hs : s.card ≤ p} {hu : u.card ≤ p}
    (he : short D s h hs = short D u h' hu) : s = u := by
  apply Finset.eq_of_veq
  rw [← short_read D s h hs, ← short_read D u h' hu, he]

def dictionary (B : Book ρ) (S : Finset Point) (N : ℕ) : Finset (Point × ℝ) :=
  (starts (S ∪ B.points N)) ×ˢ B.offsets N

theorem dict_contains (B : Book ρ) (S : Finset Point) (A : Set Point) (w : Word)
    (hw : wl w ≤ N) :
    steps (S ∪ B.cuts w) A (ρ w) ⊆ dictionary B S N := by
  rintro ⟨a, d⟩ ha
  obtain ⟨hstart, _, hshift⟩ := mem_steps.mp ha
  rw [← hshift]
  refine mem_product.mpr ⟨?_, B.has_offset w N hw a⟩
  simp only [starts, mem_insert, mem_union] at hstart ⊢
  rcases hstart with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (B.has_point w N hw h))

theorem dict_card (B : Book ρ) {S : Finset Point} (hS : S.card ≤ N) :
    Fintype.card ↥(dictionary B S N) + 1 ≤ (N+2)^(2*B.d+3) := by
  rw [Fintype.card_coe, dictionary, card_product]
  have h : (starts (S ∪ B.points N)).card ≤ S.card+1+(B.points N).card := by
    refine (card_insert_le _ _).trans ?_
    have h' := card_union_le S (B.points N)
    omega
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1).trans
    (alphabet_bound hS (B.points_bound _) (B.offsets_bound _))

theorem cells_card (i : α) (E : α → Set Point) (S : Finset Point) (f : Equiv.Perm Point) :
    (cells i E S f).card ≤ (active S (⋃ j, E j)).card := card_image_le

theorem measure_difference {μ : Mean} (hi : Invariant μ ρ)
    (v w : Word) (A : Set Point) :
    μ (A \ (ρ (v⁻¹*w) ⁻¹' A)) = μ (ρ w '' A \ ρ v '' A) := by
  rw [← hi w (ρ w '' A \ ρ v '' A)]
  congr 1
  ext x
  simp [Equiv.image_eq_preimage_symm]

end Entropy
open Entropy

theorem entropy (ρ : Action) (B : Book ρ) (C : ℕ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ N k : ℕ, N = 2^((t+1)^4 - t^2) → k = t^4 →
    ∀ μ : Mean, Invariant μ ρ →
    ∀ (E : Fin k → Set Point) (s : Finset Point),
      s.card ≤ N / t^5 → (∀ j, CutsSet s (E j)) →
      (∀ i j, i ≠ j → Disjoint (E i) (E j)) →
    ∀ (i : Fin k) (W : Finset Word), 2^(N-1) ≤ W.card →
      (∀ w ∈ W, wl w ≤ N) →
      (∀ w ∈ W, ((B.cuts w).filter fun x => x ∈ E i).card ≤ C * N / t^5) →
      (∀ w ∈ W, ((B.cuts w).filter fun x => x ∈ ⋃ j, E j).card ≤ C * N / t) →
    ∃ H : Finset Word, 2^(N/2) ≤ H.card ∧
      ∀ h ∈ H, wl h ≤ 2*N ∧
        (∀ x ∈ E i, ρ h x = x) ∧
        ∀ j, μ (E j \ (ρ h ⁻¹' E j)) ≤ 1/(t:ℝ)^24 := by
  refine ⟨threshold C B.d, ?_⟩
  intro t ht N k hN hk μ hi E s hs hE hd i W hW hw hc hc'
  have ht' : 4*(C+3) ≤ t := by unfold threshold at ht; omega
  have hpos : 0 < t := by omega
  have hN' := lower_N hN
  let D := dictionary B s N
  let A (w : W) := steps (s ∪ B.cuts w.val) (E i) (ρ w.val)
  have hD (w : W) : A w ⊆ D := dict_contains B s _ _ (hw w w.property)
  have hA (w : W) : (A w).card ≤ small C N t :=
    card_image_le.trans
      ((active_bound ..).trans (small_le hpos hN' hs (hc w w.property)))
  let U (w : W) := cells i E (s ∪ B.cuts w.val) (ρ w.val)
  have hU (w : W) : (U w).card ≤ large C N t :=
    (cells_card ..).trans
      ((active_bound ..).trans (large_le hpos hN' hs (hc' w w.property)))
  let β := Records ↥D (Fin k) (Fin (grid N t + 1)) (small C N t) (large C N t)
  let F (w : W) : β :=
    (short D (A w) (hD w) (hA w), codeCell (bin μ (grid N t)) (U w) (hU w))
  have hβ : Fintype.card β * 2^(N/2) < Fintype.card ↥W := by
    rw [Fintype.card_coe]
    exact (compressed ht hN hk (dict_card B (hs.trans (Nat.div_le_self _ _)))).trans_le hW
  obtain ⟨v, Z, hZ, he⟩ := popular F (2^(N/2)) hβ
  let f (w : W) : Word := v.val⁻¹ * w.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (mul_left_cancel h)
  refine ⟨Z.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hf]
    exact hZ.le
  · intro h hh
    obtain ⟨w, hwZ, rfl⟩ := mem_image.mp hh
    have ha : A w = A v := short_inj
      (h := hD w) (h' := hD v) (hs := hA w) (hu := hA v) (congrArg Prod.fst (he w hwZ))
    have hu : codeCell (bin μ (grid N t)) (U w) (hU w) =
        codeCell (bin μ (grid N t)) (U v) (hU v) := congrArg Prod.snd (he w hwZ)
    refine ⟨?_, ?_, ?_⟩
    · refine (wl_mul_le _ _).trans ?_
      rw [wl_inv, two_mul]
      exact Nat.add_le_add (hw v v.property) (hw w w.property)
    · intro x hx
      have heq := steps_determine (B.correct w) (B.correct v) (hE i) ha hx
      simp [f, heq]
    · intro j
      have hu' := code_diff (hs := hU w) (hu := hU v) (grid_pos hpos hN')
        (cells_proper i E _ _) (cells_proper i E _ _) hu j
      unfold U at hu'
      rw [cells_union i j (B.correct w) hE hd, cells_union i j (B.correct v) hE hd] at hu'
      unfold f
      rw [measure_difference hi]
      exact hu'.trans (grid_err ht' hN')

end IET35
