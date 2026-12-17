import Problem
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
Counting by a finite label and a tuple of sections. All the lengths are allowed to
depend on the element of the ball and on the radius.
-/
set_option autoImplicit false
open scoped Classical
open Finset

namespace SlowGrowth.Entropy

variable {G I A : Type} [Group G] [Fintype I] [Fintype A]

theorem vol_pos (S : Finset G) (n : ℕ) : 0 < volume S n := by
  have hid : (1 : G) ∈ ball S n := by
    induction n with
    | zero => simp [ball]
    | succ n ih =>
      rw [ball]
      exact mem_biUnion.mpr ⟨1, ih, mem_image.mpr ⟨1, by simp [letters], one_mul _⟩⟩
  exact card_pos.mpr ⟨1, hid⟩

/-- One length tuple actually attained in the ball gives the counting bound. -/
theorem count (S : Finset G) (n : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1)
    (head : ↥(ball S n) → A) (sec : ↥(ball S n) → I → G)
    (hinj : Function.Injective (fun x => (head x, sec x)))
    (hsec : ∀ x, ∃ len : I → ℕ,
      ((∑ i, len i : ℕ) : ℝ) ≤ ρ * n ∧ ∀ i, sec x i ∈ ball S (len i)) :
    ∃ len : I → ℕ, ((∑ i, len i : ℕ) : ℝ) ≤ ρ * n ∧
      volume S n ≤ Fintype.card A * (n+1) ^ Fintype.card I *
        ∏ i, volume S (len i) := by
  choose len hlen hmem using hsec
  have hbound (x : ↥(ball S n)) (i : I) : len x i ≤ n := by
    have hs : ((∑ j, len x j : ℕ) : ℝ) ≤ n :=
      (hlen x).trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hρ)
    exact (single_le_sum (f := len x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.cast_le.mp hs)
  let shape : ↥(ball S n) → I → Fin (n+1) :=
    fun x i => ⟨len x i, Nat.lt_succ_of_le (hbound x i)⟩
  let t := univ.image shape
  let fiber := fun y => univ.filter (fun x => shape x = y)
  have ht : t.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (ball S n).card from vol_pos S n)
    exact ⟨shape ⟨x, hx⟩, mem_image_of_mem shape (mem_univ _)⟩
  obtain ⟨y, hy, hmax⟩ := t.exists_max_image (fun y => (fiber y).card) ht
  obtain ⟨x, _, rfl⟩ := mem_image.mp hy
  refine ⟨len x, hlen x, ?_⟩

  -- The fiber of the chosen tuple embeds into a product of smaller balls.
  have hmem' (z : ↥(fiber (shape x))) (i : I) : sec z.val i ∈ ball S (len x i) := by
    have hz : shape z.val = shape x := (mem_filter.mp z.property).2
    have hi : len z.val i = len x i := congrArg Fin.val (congrFun hz i)
    rw [← hi]
    exact hmem z.val i
  let enc : ↥(fiber (shape x)) → A × ((i : I) → ↥(ball S (len x i))) :=
    fun z => (head z.val, fun i => ⟨sec z.val i, hmem' z i⟩)
  have he : Function.Injective enc := by
    intro z w h
    apply Subtype.ext
    apply hinj
    have heq := Prod.mk.inj h
    exact Prod.ext heq.1 (funext fun i => congrArg Subtype.val (congrFun heq.2 i))
  have hf : (fiber (shape x)).card ≤ Fintype.card A * ∏ i, volume S (len x i) := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, volume] using
      Fintype.card_le_of_injective enc he

  -- There are at most (n+1)^d possible tuples. Bound every fiber by the largest.
  have hs : (univ : Finset ↥(ball S n)).card = ∑ y ∈ t, (fiber y).card :=
    card_eq_sum_card_fiberwise (f := shape) (fun _ hz => mem_image_of_mem shape hz)
  have hc : t.card ≤ (n+1) ^ Fintype.card I := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using card_le_univ t
  calc
    volume S n = (univ : Finset ↥(ball S n)).card := by
      rw [card_univ, Fintype.card_coe, volume]
    _ = ∑ y ∈ t, (fiber y).card := hs
    _ ≤ t.card * (fiber (shape x)).card := by
      simpa only [smul_eq_mul] using
        sum_le_card_nsmul t (fun y => (fiber y).card) (fiber (shape x)).card hmax
    _ ≤ (n+1) ^ Fintype.card I * (Fintype.card A * ∏ i, volume S (len x i)) :=
      Nat.mul_le_mul hc hf
    _ = _ := by rw [← mul_assoc, mul_comm _ (Fintype.card A)]

end SlowGrowth.Entropy
