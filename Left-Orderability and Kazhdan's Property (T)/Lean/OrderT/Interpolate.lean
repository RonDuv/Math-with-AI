import OrderT.Periodic
/-! Extending an increasing graph from dense subsets of the unit interval.
A supremum of functions with slopes between 1/32 and 32 gives the extension. -/
set_option autoImplicit false
noncomputable section
namespace OrderT

def Fills {α : Type} (u : α → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ δ : ℝ, 0 < δ → ∃ p, |u p - t| < δ

private def tent (x : ℝ) := min (32*x) (x/32)

private theorem tent_slope {x y : ℝ} (h : x ≤ y) : Slope 32 (y-x) (tent y-tent x) := by
  unfold tent Slope
  constructor
  · rcases le_total (32*x) (x/32) with e|e
    · rw [min_eq_left e]
      linarith [min_le_left (32*y) (y/32)]
    · rw [min_eq_right e]
      linarith [min_le_right (32*y) (y/32)]
  · rcases le_total (32*y) (y/32) with e|e
    · rw [min_eq_left e]
      linarith [min_le_left (32*x) (x/32)]
    · rw [min_eq_right e]
      linarith [min_le_right (32*x) (x/32)]

variable {α : Type} {u v : α → ℝ}

/-- Every ordered pair of graph points satisfies the slope inequalities. -/
structure GraphBounds (u v : α → ℝ) : Prop where
  src : ∀ p, 0 ≤ u p ∧ u p ≤ 1
  tgt : ∀ p, 0 ≤ v p ∧ v p ≤ 1
  full : Fills u
  onto : Fills v
  slope : ∀ p q, u p ≤ u q → Slope 32 (u q-u p) (v q-v p)

namespace GraphBounds

private def family (u v : α → ℝ) (x : ℝ) : Set ℝ :=
  Set.range fun p => v p + tent (x-u p)

private def env (u v : α → ℝ) (x : ℝ) : ℝ := sSup (family u v x)

variable (h : GraphBounds u v)
include h

private theorem bdd (x : ℝ) : BddAbove (family u v x) := by
  refine ⟨1 + 32*x, ?_⟩
  rintro _ ⟨p,rfl⟩
  change v p + tent (x-u p) ≤ 1 + 32*x
  unfold tent
  linarith [(h.src p).1,(h.tgt p).2,min_le_left (32*(x-u p)) ((x-u p)/32)]

private theorem lb (p : α) (x : ℝ) : v p + tent (x-u p) ≤ env u v x :=
  le_csSup (h.bdd x) ⟨p,rfl⟩

private theorem ub (x z : ℝ) (k : ∀ p, v p + tent (x-u p) ≤ z) : env u v x ≤ z := by
  obtain ⟨p,_⟩ := h.full 0 le_rfl zero_le_one 1 zero_lt_one
  exact csSup_le ⟨_,p,rfl⟩ (by rintro _ ⟨q,rfl⟩; exact k q)

private theorem match_point (p : α) : env u v (u p) = v p := by
  refine le_antisymm (h.ub _ _ ?_) ?_
  · intro q
    rcases le_total (u q) (u p) with a|a
    · have b := (h.slope q p a).2
      unfold tent
      linarith [min_le_right (32*(u p-u q)) ((u p-u q)/32)]
    · have b := (h.slope p q a).1
      unfold tent
      linarith [min_le_left (32*(u p-u q)) ((u p-u q)/32)]
  · simpa [tent] using h.lb p (u p)

private theorem regular : Bi 32 (env u v) := by
  refine ⟨by norm_num, ?_⟩
  intro x y e
  constructor
  · have : env u v y ≤ env u v x + 32*(y-x) := by
      apply h.ub
      intro p
      linarith [(tent_slope (show x-u p ≤ y-u p by linarith)).1, h.lb p x]
    linarith
  · have : env u v x ≤ env u v y - (y-x)/32 := by
      apply h.ub
      intro p
      linarith [(tent_slope (show x-u p ≤ y-u p by linarith)).2, h.lb p y]
    linarith

private theorem first : env u v 0 = 0 := by
  apply le_antisymm
  · by_contra! ht
    obtain ⟨p,hp⟩ := h.onto 0 le_rfl zero_le_one _ ht
    have k := h.regular.sm.monotone (h.src p).1
    rw [h.match_point] at k
    linarith [(abs_lt.mp hp).2]
  · by_contra! ht
    obtain ⟨p,hp⟩ := h.full 0 le_rfl zero_le_one (-env u v 0/32) (by linarith)
    have k := (h.regular.slope (h.src p).1).1
    rw [h.match_point] at k
    linarith [(h.tgt p).1,(abs_lt.mp hp).2]

private theorem last : env u v 1 = 1 := by
  apply le_antisymm
  · by_contra! ht
    obtain ⟨p,hp⟩ := h.full 1 zero_le_one le_rfl ((env u v 1 - 1)/32) (by linarith)
    have k := (h.regular.slope (h.src p).2).1
    rw [h.match_point] at k
    linarith [(h.tgt p).2,(abs_lt.mp hp).1]
  · by_contra! ht
    obtain ⟨p,hp⟩ := h.onto 1 zero_le_one le_rfl (1-env u v 1) (by linarith)
    have k := h.regular.sm.monotone (h.src p).2
    rw [h.match_point] at k
    linarith [(abs_lt.mp hp).1]

theorem realize : ∃ f : Lift, Bi 32 f ∧ f 0 = 0 ∧ ∀ p, f (u p) = v p := by
  have hp : env u v (0+1) = env u v 0 + 1 := by rw [zero_add,h.last,h.first,zero_add]
  refine ⟨extend 0 (env u v) h.regular.one (h.regular.onSeg _ _) hp, extend_bi,?_,?_⟩
  · rw [extend_eq le_rfl (by norm_num),h.first]
  · intro p
    rw [extend_eq (h.src p).1 (by simpa using (h.src p).2),h.match_point]

end GraphBounds

theorem Fills.near (h : Fills u) {f g : Lift} {L M D : ℝ} (bf : Bi L f) (bg : Bi M g)
    (k : ∀ p, |f (u p) - g (u p)| ≤ D) : ∀ x : ℝ, |f x - g x| ≤ D := by
  apply restrict_near f g 0
  intro x hx hx'
  rw [zero_add] at hx'
  by_contra! ht
  have hsum : 0 < L+M := add_pos bf.pos bg.pos
  obtain ⟨p,hp⟩ := h x hx hx' _ (div_pos (sub_pos.mpr ht) hsum)
  have d := (lt_div_iff₀ hsum).mp hp
  have t := abs_sub_le (f x) (f (u p)) (g x)
  have t' := abs_sub_le (f (u p)) (g (u p)) (g x)
  rw [abs_sub_comm (f x) (f (u p))] at t
  linarith [bf.abs_sub (u p) x,bg.abs_sub (u p) x,k p]

theorem Fills.unique (h : Fills u) {f g : Lift} {L M : ℝ} (bf : Bi L f) (bg : Bi M g)
    (k : ∀ p, f (u p) = g (u p)) : f = g := by
  ext x
  have a := h.near (D := 0) bf bg (fun p => by simp [k p]) x
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm a (abs_nonneg _)))

end OrderT
