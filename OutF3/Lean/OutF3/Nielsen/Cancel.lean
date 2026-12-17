import OutF3.Nielsen.Order

/-! Exact cancellation at the longest common initial segment of two reduced words. -/

set_option autoImplicit false

namespace OutF3.Nielsen

open List FreeGroup

theorem prefix_of_common {u v w : List Letter} (hu : u <+: w) (hv : v <+: w)
    (h : u.length ≤ v.length) : u <+: v := by
  rcases List.prefix_or_prefix_of_prefix hu hv with hh | hh
  · exact hh
  · rw [hh.eq_of_length_le h]

theorem take_prefix_of_le {k : ℕ} {u v : List Letter}
    (h : u <+: v) (hk : k ≤ u.length) : v.take k <+: u :=
  prefix_of_common (take_prefix _ _) h ((length_take.le).trans <| (min_le_left _ _).trans hk)

theorem prefix_take_of_le {k : ℕ} {u v : List Letter}
    (h : u <+: v) (hk : u.length ≤ k) : u <+: v.take k :=
  prefix_of_common h (take_prefix _ _) (by rw [length_take]; exact le_min hk h.length_le)

private theorem split_lists (u v : List Letter) :
    ∃ p q r : List Letter, u = p ++ q ∧ v = p ++ r ∧
      (∀ x ∈ q.head?, ∀ y ∈ r.head?, x ≠ y) ∧
      (∀ w : List Letter, w <+: u → w <+: v → w <+: p) := by
  induction u generalizing v with
  | nil => exact ⟨[], [], v, rfl, rfl, by simp, fun _ h _ => h⟩
  | cons x u ih =>
    cases v with
    | nil => exact ⟨[], x :: u, [], rfl, rfl, by simp, fun _ _ h => h⟩
    | cons y v =>
      by_cases hxy : x = y
      · subst y
        obtain ⟨p, q, r, hu, hv, hd, hm⟩ := ih v
        refine ⟨x :: p, q, r, by rw [hu, cons_append], by rw [hv, cons_append], hd, ?_⟩
        rintro (_ | ⟨a, w⟩) h k
        · exact nil_prefix
        · exact cons_prefix_cons.mpr ⟨(cons_prefix_cons.mp h).1,
            hm _ (cons_prefix_cons.mp h).2 (cons_prefix_cons.mp k).2⟩
      · refine ⟨[], x :: u, y :: v, rfl, rfl, by simp [hxy], ?_⟩
        rintro (_ | ⟨a, w⟩) h k
        · exact nil_prefix
        · exact False.elim (hxy ((cons_prefix_cons.mp h).1.symm.trans (cons_prefix_cons.mp k).1))

private theorem invRev_append_reduced {q r : List Letter} (hq : IsReduced q) (hr : IsReduced r)
    (h : ∀ x ∈ q.head?, ∀ y ∈ r.head?, x ≠ y) : IsReduced (invRev q ++ r) := by
  have hi : IsReduced (invRev q) := by
    rw [isReduced_iff_reduce_eq, reduce_invRev, hq.reduce_eq]
  refine List.isChain_append.mpr ⟨hi, hr, ?_⟩
  intro a ha b hb heq
  change a ∈ (List.map bar q).reverse.getLast? at ha
  rw [List.getLast?_reverse, List.head?_map, Option.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  have hn := h x hx b hb
  have hne : x.2 ≠ b.2 := fun hh => hn (Prod.ext heq hh)
  change (!x.2) = b.2
  cases ex : x.2 <;> cases eb : b.2 <;> simp_all

/-- In X⁻¹Y the longest common prefix p cancels and all of the two
complementary pieces survive. -/
theorem cancel_prefix (X Y : W) :
    ∃ p q r : List Letter, X.toWord = p ++ q ∧ Y.toWord = p ++ r ∧
      (X⁻¹ * Y).toWord = invRev q ++ r ∧
      (∀ w : List Letter, w <+: X.toWord → w <+: Y.toWord → w <+: p) := by
  obtain ⟨p, q, r, hx, hy, hd, hm⟩ := split_lists X.toWord Y.toWord
  refine ⟨p, q, r, hx, hy, ?_, hm⟩
  have hq : IsReduced q := by
    have H : IsReduced (p ++ q) := hx ▸ (isReduced_toWord (x := X))
    exact H.infix (List.suffix_append _ _).isInfix
  have hr : IsReduced r := by
    have H : IsReduced (p ++ r) := hy ▸ (isReduced_toWord (x := Y))
    exact H.infix (List.suffix_append _ _).isInfix
  have hx' : X = mk p * mk q := by rw [mul_mk, ← hx, mk_toWord]
  have hy' : Y = mk p * mk r := by rw [mul_mk, ← hy, mk_toWord]
  rw [hx', hy', mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mk, mul_mk,
    toWord_mk, (invRev_append_reduced hq hr hd).reduce_eq]

end OutF3.Nielsen
