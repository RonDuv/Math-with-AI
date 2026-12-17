import IET35.Means
import IET35.EntropyCount

/-! Quantize cumulative masses at cell endpoints. Equal bins need not represent
nearby reals, but they determine lower intervals to small error for the mean. -/

set_option autoImplicit false
noncomputable section
namespace IET35.Entropy
open Classical Finset

variable {μ : Mean} {Q m : ℕ} {κ : Type}

def lower (z : ℝ) : Set Point := {x | x.val < z}

def bin (μ : Mean) (Q : ℕ) (z : ℝ) : Fin (Q + 1) :=
  ⟨⌊μ (lower z) * Q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    ((mul_le_mul_of_nonneg_right (μ.le_one _) (Nat.cast_nonneg Q)).trans_eq (one_mul _)))⟩

theorem bin_diff (hQ : 0 < Q) {z r : ℝ}
    (h : bin μ Q z = bin μ Q r) (horder : r ≤ z) :
    μ (lower z \ lower r) ≤ 1/(Q : ℝ) := by
  rw [μ.diff (fun _ hx => lt_of_lt_of_le hx horder)]
  apply (le_div_iff₀ (by positivity : 0 < (Q : ℝ))).mpr
  have hh : ⌊μ (lower z) * Q⌋₊ = ⌊μ (lower r) * Q⌋₊ := congrArg Fin.val h
  have hz := Nat.lt_floor_add_one (μ (lower z) * Q)
  rw [hh] at hz
  have hr := Nat.floor_le (mul_nonneg (μ.nonneg (lower r)) (Nat.cast_nonneg Q))
  linarith

def rep (μ : Mean) (Q : ℕ) (b : Fin (Q + 1)) : ℝ :=
  if h : ∃ r, bin μ Q r = b then h.choose else 0

theorem rep_bin (μ : Mean) (Q : ℕ) (z : ℝ) :
    bin μ Q (rep μ Q (bin μ Q z)) = bin μ Q z := by
  have h : ∃ r, bin μ Q r = bin μ Q z := ⟨z, rfl⟩
  rw [rep, dite_eq_left h]
  exact h.choose_spec

def bad (μ : Mean) (Q : ℕ) (z : ℝ) : Set Point :=
  {x | ¬ (x.val < rep μ Q (bin μ Q z) ↔ x.val < z)}

theorem bad_bound (hQ : 0 < Q) (μ : Mean) (z : ℝ) :
    μ (bad μ Q z) ≤ 1/(Q : ℝ) := by
  let r := rep μ Q (bin μ Q z)
  rcases le_total r z with h|h
  · refine le_trans (μ.mono ?_) (bin_diff hQ (rep_bin μ Q z).symm h)
    intro x hx
    change ¬(x.val < r ↔ x.val < z) at hx
    exact ⟨by by_contra hz; exact hx ⟨fun hr => hr.trans_le h, fun he => False.elim (hz he)⟩,
      fun hr => hx ⟨fun he => he.trans_le h, fun _ => hr⟩⟩
  · refine le_trans (μ.mono ?_) (bin_diff hQ (rep_bin μ Q z) h)
    intro x hx
    change ¬(x.val < r ↔ x.val < z) at hx
    exact ⟨by by_contra hr; exact hx ⟨fun he => False.elim (hr he), fun hz => hz.trans_le h⟩,
      fun hz => hx ⟨fun _ => hz, fun he => he.trans_le h⟩⟩

def exceptions (μ : Mean) (Q : ℕ) (s : Finset (Cell κ)) : Set Point :=
  ⋃ p ∈ s, bad μ Q p.2.1 ∪ bad μ Q p.2.2

theorem exceptions_bound (hQ : 0 < Q) (μ : Mean) {s : Finset (Cell κ)}
    (hs : s.card ≤ m) :
    μ (exceptions μ Q s) ≤ m * (2 / (Q : ℝ)) := by
  refine (μ.biUnion_le s fun p => bad μ Q p.2.1 ∪ bad μ Q p.2.2).trans ?_
  calc
    _ ≤ ∑ _p ∈ s, (2 / (Q : ℝ)) := by
      apply sum_le_sum
      intro p _
      refine (μ.union_le ..).trans ?_
      exact (add_le_add (bad_bound hQ μ p.2.1) (bad_bound hQ μ p.2.2)).trans_eq (by ring)
    _ = s.card * (2 / (Q : ℝ)) := by simp
    _ ≤ m * (2 / (Q : ℝ)) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hs) (by positivity)

theorem decode_off {s : Finset (Cell κ)} (hs : s.card ≤ m)
    (hp : ∀ p ∈ s, p.2.1 ≤ p.2.2) (j : κ) {x : Point} (hx : x ∉ exceptions μ Q s) :
    x ∈ decode (rep μ Q) (codeCell (bin μ Q) s hs) j ↔ x ∈ unionCells s j := by
  apply mem_decode hp
  · intro a ha
    by_contra h
    exact hx (Set.mem_iUnion₂.mpr ⟨a, ha, Or.inl h⟩)
  · intro a ha
    by_contra h
    exact hx (Set.mem_iUnion₂.mpr ⟨a, ha, Or.inr h⟩)

theorem code_diff (hQ : 0 < Q) {s u : Finset (Cell κ)}
    {hs : s.card ≤ m} {hu : u.card ≤ m}
    (hp : ∀ p ∈ s, p.2.1 ≤ p.2.2) (hp' : ∀ p ∈ u, p.2.1 ≤ p.2.2)
    (he : codeCell (bin μ Q) s hs = codeCell (bin μ Q) u hu) (j : κ) :
    μ (unionCells s j \ unionCells u j) ≤ 4 * m / (Q : ℝ) := by
  have hsub : unionCells s j \ unionCells u j ⊆ exceptions μ Q s ∪ exceptions μ Q u := by
    rintro x ⟨hx, hx'⟩
    by_cases hxs : x ∈ exceptions μ Q s
    · exact Or.inl hxs
    · right
      by_contra hxu
      have hm := (decode_off hs hp j hxs).mpr hx
      rw [he] at hm
      exact hx' ((decode_off hu hp' j hxu).mp hm)
  refine (μ.mono hsub).trans ((μ.union_le ..).trans ?_)
  exact (add_le_add (exceptions_bound hQ μ hs) (exceptions_bound hQ μ hu)).trans_eq (by ring)

end IET35.Entropy
