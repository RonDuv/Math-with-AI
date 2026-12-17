import IET35.TreeMass
import IET35.Free

/-! Counting options through a commutator. Equal values differ on the left
by a translate of a cyclic centralizer, with a length budget for the difference. -/

set_option autoImplicit false
noncomputable section
namespace IET35.Tree
open Finset

private theorem comm_fiber {x y v : Word} (he : comm x v = comm y v) :
    Commute (y⁻¹ * x) v := by
  have h : x * v * x⁻¹ = y * v * y⁻¹ := mul_right_cancel he
  change y⁻¹ * x * v = v * (y⁻¹ * x)
  calc
    _ = y⁻¹ * (x * v * x⁻¹) * x := by group
    _ = _ := by rw [h]; group

theorem comm_count {L R : ℕ} (hR : 2 * (2*L + 1) ≤ R)
    {A : Finset Word} (hA : ∀ x ∈ A, wl x ≤ L)
    {v : Word} (hv : v ≠ 1) :
    A.card ≤ (A.image fun x => comm x v).card * R := by
  obtain ⟨C, hC, hcover⟩ := centralCover hv (2*L)
  let f := fun x => comm x v
  let Y := A.image f
  have he : A.filter (fun x => f x ∈ Y) = A :=
    filter_eq_self.mpr fun x hx => mem_image_of_mem f hx
  calc
    A.card = ∑ y ∈ Y, (A.filter fun x => f x = y).card := by
      rw [sum_card_fiberwise_eq_card_filter, he]
    _ ≤ ∑ _y ∈ Y, R := by
      apply sum_le_sum
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      have hs : A.filter (fun x => f x = f z) ⊆ C.image (fun c => z*c) := by
        intro x hx
        obtain ⟨hx, heq⟩ := mem_filter.mp hx
        apply mem_image.mpr
        refine ⟨z⁻¹ * x, hcover _ ?_ (comm_fiber heq), by simp⟩
        have hlen := wl_mul_le z⁻¹ x
        rw [wl_inv] at hlen
        have hx' := hA x hx
        have hz' := hA z hz
        omega
      exact (card_le_card hs).trans (card_image_le.trans (hC.trans hR))
    _ = _ := by simp [Y, f]

theorem avoid_commuting {L R : ℕ} (hR : 2 * (2*L + 1) ≤ R)
    {A : Finset Word} (hA : ∀ x ∈ A, wl x ≤ L) (ha : R < A.card)
    {v : Word} (hv : v ≠ 1) :
    ∃ x ∈ A, ¬ Commute x v := by
  obtain ⟨C, hC, hcover⟩ := centralCover hv (2*L)
  by_contra! hn
  have hsub : A ⊆ C := fun x hx => hcover x ((hA x hx).trans (by omega)) (hn x hx)
  exact ha.not_ge ((card_le_card hsub).trans (hC.trans hR))

theorem choose_nontrivial {R : ℕ} (hR : 1 ≤ R) {A : Finset Word}
    (ha : R < A.card) : ∃ x ∈ A, x ≠ 1 := by
  by_contra! h
  have hs : A ⊆ {1} := fun x hx => mem_singleton.mpr (h x hx)
  have he := card_le_card hs
  rw [card_singleton] at he
  omega

end IET35.Tree
