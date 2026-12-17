import OutF3.Nielsen.Cancel

/-!
A preferred initial segment chooses a side at every midpoint. The preferred lengths
for a word and its inverse sum to one more than the word length. Thus cancellation
on one side that falls short of its preferred segment leaves the other one intact.
-/

set_option autoImplicit false

namespace OutF3.Nielsen

open List FreeGroup

/-- The preferred length is just over half, except on the larger side of an
even-length word where we take exactly half. -/
def cut (X : W) : ℕ :=
  (size X + 1) / 2 + if size X % 2 = 0 ∧ key X < key X⁻¹ then 1 else 0

def pref (X : W) := X.toWord.take (cut X)

theorem cut_le_size (X : W) : cut X ≤ size X := by
  by_cases h : X = 1
  · simp [cut, h, size]
  · have := size_pos h
    unfold cut
    split <;> omega

theorem cut_pos {X : W} (h : X ≠ 1) : 0 < cut X := by
  have := size_pos h
  unfold cut
  omega

theorem cut_add_inv {X : W} (h : X ≠ 1) : cut X + cut X⁻¹ = size X + 1 := by
  have := key_ne_inv h
  rw [cut, cut, size_inv, inv_inv]
  split_ifs <;> omega

@[simp] theorem pref_length (X : W) : (pref X).length = cut X :=
  length_take.trans (min_eq_left (cut_le_size X))

theorem pref_prefix (X : W) : pref X <+: X.toWord := take_prefix _ _

theorem half_prefix (X : W) : half X <+: pref X := by
  apply prefix_take_of_le (take_prefix _ _)
  change (half X).length ≤ cut X
  rw [length_half, cut]
  omega

theorem pref_singleton {X : W} {x : Letter} (hx : X ≠ 1) (h : pref X <+: [x]) :
    cut X = 1 := by
  have h₁ := h.length_le
  rw [pref_length, length_singleton] at h₁
  exact le_antisymm h₁ (cut_pos hx)

/-- Preferred prefixes of equal length words sharing a common extension
determine the same initial half. -/
theorem key_eq_of_common {X Y : W} {w : List Letter}
    (h : size X = size Y) (hx : pref X <+: w) (hy : pref Y <+: w) : key X = key Y := by
  have hl : (half X).length = (half Y).length := by rw [length_half, length_half, h]
  have hh := prefix_of_common ((half_prefix _).trans hx) ((half_prefix _).trans hy) hl.le
  rw [key, key, h, hh.eq_of_length hl]

theorem no_common_inv {X : W} {w : List Letter} (h : X ≠ 1) (hx : pref X <+: w)
    (hi : pref X⁻¹ <+: w) : False :=
  key_ne_inv h (key_eq_of_common (size_inv X).symm hx hi)

/-- Among two preferred prefixes of one word, the one of smaller weight is
contained in the other. The comparison of the inverse keys settles even ties. -/
theorem pref_mono {X Y : W} {w : List Letter}
    (h : wt X < wt Y) (hx : pref X <+: w) (hy : pref Y <+: w) : pref X <+: pref Y := by
  apply prefix_of_common hx hy
  rw [pref_length, pref_length]
  rcases lt_or_eq_of_le (size_le_of_wt_le h.le) with hs | hs
  · unfold cut
    split_ifs <;> omega
  · have hk := key_eq_of_common hs hx hy
    rw [wt, wt, hk, paired_lt_right_iff] at h
    rw [cut, cut, hs, hk]
    split_ifs <;> omega

/-- A word carries the complement of its inverse's preferred prefix set into
its own preferred prefix set by left multiplication. -/
theorem pref_mul {X Y : W} (hx : X ≠ 1) (h : ¬ pref X⁻¹ <+: Y.toWord) :
    pref X <+: (X * Y).toWord := by
  obtain ⟨p, q, r, hq, hr, hprod, _⟩ := cancel_prefix X⁻¹ Y
  rw [inv_inv] at hprod
  have hp : p.length < cut X⁻¹ := by
    by_contra! hc
    apply h
    have hu : p <+: X⁻¹.toWord := ⟨q, hq.symm⟩
    exact (take_prefix_of_le hu hc).trans ⟨r, hr.symm⟩
  have hs : size X = p.length + q.length := by
    rw [← size_inv X, size, hq, length_append]
  have hi : cut X ≤ (invRev q).length := by
    rw [invRev_length]
    have := cut_add_inv hx
    omega
  have hx' : X.toWord = invRev q ++ invRev p := by
    rw [← invRev_append, ← hq, toWord_inv, invRev_invRev]
  rw [hprod, pref, hx', take_append_of_le_length hi]
  exact (take_prefix _ _).trans (prefix_append _ _)

end OutF3.Nielsen
