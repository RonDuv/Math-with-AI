import OutF3.Nielsen.Prefixes

/-! The preferred-prefix test for shortening and its consequences for nested reductions. -/

set_option autoImplicit false

namespace OutF3.Nielsen

open List FreeGroup

private theorem wt_tie {X Y : W} {p q r : List Letter}
    (hx : X.toWord = p ++ q) (hy : Y.toWord = p ++ r)
    (hz : (X⁻¹ * Y).toWord = invRev q ++ r)
    (he : p.length = q.length) (hl : p.length ≤ r.length) :
    wt (X⁻¹ * Y) < wt Y ↔ key X⁻¹ < key X := by
  have sx : size X = p.length + q.length := by rw [size, hx, length_append]
  have sy : size Y = p.length + r.length := by rw [size, hy, length_append]
  have sz : size (X⁻¹ * Y) = size Y := by
    rw [sy, size, hz, length_append, invRev_length, he]
  have hx₁ : half X = p := by
    rw [half, show (size X + 1) / 2 = p.length by omega, hx, take_left]
  have hx₂ : half X⁻¹ = invRev q := by
    rw [half, size_inv, toWord_inv, hx, invRev_append,
      show (size X + 1) / 2 = (invRev q).length by rw [invRev_length]; omega, take_left]
  have hy₁ : p.length ≤ (size Y + 1) / 2 := by omega
  have hy₂ : (invRev q).length ≤ (size Y + 1) / 2 := by rw [invRev_length]; omega
  have hr : (size Y + 1) / 2 ≤ (invRev r).length := by rw [invRev_length]; omega
  have hb : half (X⁻¹ * Y)⁻¹ = half Y⁻¹ := by
    rw [half, half, size_inv, size_inv, sz, toWord_inv, toWord_inv, hz, hy,
      invRev_append, invRev_append, take_append_of_le_length hr, take_append_of_le_length hr]
  have hk : key (X⁻¹ * Y)⁻¹ = key Y⁻¹ := by
    rw [key, key, size_inv, size_inv, sz, hb]
  rw [wt, wt, hk, paired_lt_left_iff]
  unfold key
  rw [size_inv, sz, hx₁, hx₂, Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_left]
  rw [half, half, sz, hz, hy, take_append, take_append, take_of_length_le hy₂,
    take_of_length_le hy₁, invRev_length, ← he, code_append_lt_iff]

/-- When X is no longer than Y, multiplying Y by X⁻¹ reduces its weight
exactly when Y starts with the preferred initial segment of X. -/
theorem shorten_iff {X Y : W} (hx : X ≠ 1) (h : size X ≤ size Y) :
    wt (X⁻¹ * Y) < wt Y ↔ pref X <+: Y.toWord := by
  obtain ⟨p, q, r, hq, hr, hz, hm⟩ := cancel_prefix X Y
  have hp : pref X <+: Y.toWord ↔ cut X ≤ p.length := by
    constructor
    · intro h'
      simpa only [pref_length] using (hm _ (pref_prefix _) h').length_le
    · intro h'
      have hu : p <+: X.toWord := ⟨q, hq.symm⟩
      exact (take_prefix_of_le hu h').trans ⟨r, hr.symm⟩
  rw [hp]
  have sx : size X = p.length + q.length := by rw [size, hq, length_append]
  have sy : size Y = p.length + r.length := by rw [size, hr, length_append]
  have sz : size (X⁻¹ * Y) = q.length + r.length := by
    rw [size, hz, length_append, invRev_length]
  rcases lt_trichotomy p.length q.length with hlt | he | hgt
  · have h' : wt Y < wt (X⁻¹ * Y) := wt_lt_of_size_lt (by omega)
    unfold cut
    omega
  · rw [wt_tie hq hr hz he (by omega)]
    have := key_ne_inv hx
    unfold cut
    split <;> omega
  · have h' : wt (X⁻¹ * Y) < wt Y := wt_lt_of_size_lt (by omega)
    unfold cut
    split <;> omega

/-- Both the multiplier X and the result X⁻¹Y have smaller weight than Y. -/
structure Below (X Y : W) : Prop where
  lt : wt X < wt Y
  diff : wt (X⁻¹ * Y) < wt Y

namespace Below

variable {X Y Z : W}

theorem ne_one (h : Below X Y) : X ≠ 1 := by
  rintro rfl
  simpa using h.diff

theorem pref_prefix_of_below (h : Below X Y) : pref X <+: pref Y := by
  have hp := (shorten_iff h.ne_one (size_le_of_wt_le h.lt.le)).mp h.diff
  exact pref_mono h.lt hp (pref_prefix Y)

theorem of_prefix (h : wt X < wt Y) (hx : X ≠ 1) (hp : pref X <+: pref Y) : Below X Y :=
  ⟨h, (shorten_iff hx (size_le_of_wt_le h.le)).mpr (hp.trans (pref_prefix Y))⟩

theorem trans (h : Below X Y) (k : Below Y Z) : Below X Z :=
  of_prefix (h.lt.trans k.lt) h.ne_one (h.pref_prefix_of_below.trans k.pref_prefix_of_below)

theorem of_common (h : Below X Y) (k : Below Z Y) (hlt : wt X < wt Z) : Below X Z :=
  of_prefix hlt h.ne_one (pref_mono hlt h.pref_prefix_of_below k.pref_prefix_of_below)

theorem not_inv (h : Below X Y) (k : Below X⁻¹ Y) : False :=
  no_common_inv h.ne_one h.pref_prefix_of_below k.pref_prefix_of_below

/-- Two simultaneous choices of multiplier lie at smaller mutual distance.
This also handles choices acting at opposite ends of an entry. -/
theorem diff_lt (h : Below X Y) (k : Below Z Y) : wt (X⁻¹ * Z) < wt Y := by
  rcases lt_trichotomy (wt X) (wt Z) with hlt | he | hgt
  · exact (h.of_common k hlt).diff.trans k.lt
  · rcases wt_eq he with rfl | rfl
    · rw [inv_mul_cancel]
      exact lt_trans (wt_lt_of_size_lt (by simpa [size] using size_pos h.ne_one)) h.lt
    · exact False.elim (k.not_inv h)
  · have h' := (k.of_common h hgt).diff.trans h.lt
    rwa [← wt_inv (X⁻¹ * Z), mul_inv_rev, inv_inv]

end Below

end OutF3.Nielsen
