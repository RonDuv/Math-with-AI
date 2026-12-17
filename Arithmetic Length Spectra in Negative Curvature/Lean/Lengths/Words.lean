import Lengths.WordsBasic

/-!
# Independence from the periods of reduced words

For A = 01 and B = 02, the displacement between the two signed n-th iterates
grows at least as fast as (4n − 2)c up to a constant depending on the two basepoints.
This proves the four inequalities in the definition of independent axes directly.
-/
set_option autoImplicit false

noncomputable section

namespace Lengths.Words

variable {X : Type} [MetricSpace X] {f : Letter → Iso X} {c : ℝ}

private def Block (f : Letter → Iso X) (i j : Letter) (n : ℕ) (g : Iso X) : Prop :=
  ∃ w : Word, w.IsChain (· ≠ ·) ∧ w.head? = some i ∧ w.getLast? = some j ∧
    w.length = n ∧ eval f w = g

private theorem Block.single (i : Letter) : Block f i i 1 (f i) :=
  ⟨[i], .singleton _, rfl, rfl, rfl, by simp⟩

private theorem Block.append {i j k l : Letter} {n m : ℕ} {g h : Iso X}
    (hu : Block f i j n g) (hv : Block f k l m h) (hne : j ≠ k) :
    Block f i l (n + m) (g * h) := by
  obtain ⟨u, hru, hfu, hlu, rfl, rfl⟩ := hu
  obtain ⟨v, hrv, hfv, hlv, rfl, rfl⟩ := hv
  refine ⟨u ++ v, hru.append hrv ?_, ?_, ?_, List.length_append, eval_append _ _⟩
  · rw [hlu, hfv]
    simpa using hne
  · rw [List.head?_append, hfu]; rfl
  · rw [List.getLast?_append, hlv]; rfl

private theorem Block.pair {i j : Letter} (hne : i ≠ j) :
    Block f i j 2 (f i * f j) :=
  (Block.single i).append (Block.single j) hne

private theorem Block.pairs {i j : Letter} (hne : i ≠ j) (n : ℕ) :
    Block f i j (2 * (n + 1)) ((f i * f j) ^ (n + 1)) := by
  induction n with
  | zero => rw [pow_one]; exact Block.pair hne
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ 2 (n + 1)]
    exact ih.append (Block.pair hne) (Ne.symm hne)

private theorem Block.odd {i j : Letter} (hne : i ≠ j) (n : ℕ) :
    Block f i i (2 * n + 1) (((f i * f j) ^ n) * f i) := by
  cases n with
  | zero =>
    rw [pow_zero, one_mul]
    exact Block.single i
  | succ n =>
    exact (Block.pairs hne n).append (Block.single i) (Ne.symm hne)

private theorem Block.length {i j : Letter} {n : ℕ} {g : Iso X}
    (hu : Block f i j n g) (hne : j ≠ i) (hp : Periods f c) (hc : 0 < c) :
    translation g = (n : ℝ) * c := by
  obtain ⟨u, hru, hfu, hlu, rfl, rfl⟩ := hu
  apply hp.translation_eq hc
  refine ⟨?_, hru.append hru ?_⟩
  · rintro rfl
    contradiction
  · rw [hlu, hfu]
    simpa using hne

private theorem pow_swap (a b : Iso X) (n : ℕ) :
    a * (b * a) ^ n = (a * b) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (b * a), ← mul_assoc, ih, pow_succ]
    simp only [mul_assoc]

/-- The two common leading zeros cancel. The remaining (4n + 2) letters
alternate on both sides of a single 12 join, with first and last letters distinct. -/
theorem length_same_sign (hv : ∀ i, f i * f i = 1)
    (hp : Periods f c) (hc : 0 < c) (n : ℕ) :
    translation (((f 0 * f 1) ^ (n + 1))⁻¹ * (f 0 * f 2) ^ (n + 1)) =
      (4 * (n : ℝ) + 2) * c := by
  rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_right (hv 0),
    inv_eq_of_mul_eq_one_right (hv 1)]
  have h := ((Block.odd (f := f) (i := 1) (j := 0) (by decide) n).append
    (Block.odd (f := f) (i := 2) (j := 0) (by decide) n) (by decide)).length (by decide) hp hc
  rw [pow_succ (f 1 * f 0), pow_succ' (f 0 * f 2), ← mul_assoc _ (f 1),
    mul_assoc _ (f 0), mul_assoc (f 0), ← mul_assoc (f 0) (f 0), hv, one_mul,
    pow_swap (f 2) (f 0), h]
  push_cast
  ring

/-- Opposite signs give a reduced product of all (4n + 4) letters. -/
theorem length_opposite_sign (hp : Periods f c) (hc : 0 < c) (n : ℕ) :
    translation ((f 0 * f 1) ^ (n + 1) * (f 0 * f 2) ^ (n + 1)) =
      (4 * (n : ℝ) + 4) * c := by
  have h := ((Block.pairs (f := f) (i := 0) (j := 1) (by decide) n).append
    (Block.pairs (f := f) (i := 0) (j := 2) (by decide) n) (by decide)).length (by decide) hp hc
  rw [h]
  push_cast
  ring

theorem translation_inv [Nonempty X] (g : Iso X) : translation g⁻¹ = translation g := by
  have h (a : Iso X) : translation a⁻¹ ≤ translation a := by
    refine le_ciInf fun x => ?_
    have hle := translation_le_dist a⁻¹ (a x)
    rw [IsometryEquiv.inv_apply_self, dist_comm] at hle
    exact hle
  exact le_antisymm (h g) (by simpa using h g⁻¹)

theorem translation_swap [Nonempty X] (g h : Iso X) :
    translation (g * h) = translation (h * g) := by
  have e := translation_conj (h * g) g
  rwa [← mul_assoc, mul_assoc (g * h), mul_inv_cancel, mul_one] at e

theorem translation_flip [Nonempty X] (g h : Iso X) :
    translation (g * h⁻¹) = translation (g⁻¹ * h) := by
  rw [← translation_inv, mul_inv_rev, inv_inv, translation_swap]

theorem translation_le_orbit (g h : Iso X) (x y : X) :
    translation (g⁻¹ * h) ≤ dist (g x) (h y) + dist x y := by
  apply (translation_le_dist _ x).trans
  rw [← g.dist_eq x ((g⁻¹ * h) x), IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]
  apply (dist_triangle _ (h y) _).trans
  rw [h.dist_eq, dist_comm y x]

theorem iter_line_neg {g : Iso X} {α : ℝ → X} {L : ℝ}
    (h : ∀ t : ℝ, g (α t) = α (t + L)) (n : ℕ) :
    (g ^ n)⁻¹ (α 0) = α (-((n : ℝ) * L)) := by
  apply (g ^ n).injective
  rw [IsometryEquiv.apply_inv_self, iter_line h, neg_add_cancel]

theorem axes_independent (hv : ∀ i, f i * f i = 1)
    (hp : Periods f c) (hc : 0 < c) {α β : ℝ → X}
    (ha : ∀ t : ℝ, (f 0 * f 1) (α t) = α (t + 2 * c))
    (hb : ∀ t : ℝ, (f 0 * f 2) (β t) = β (t + 2 * c)) : Independent α β := by
  let : Nonempty X := ⟨α 0⟩
  intro s t hs ht R
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + dist (α 0) (β 0)) / c)
  have hn' := (div_lt_iff₀ hc).mp hn
  have hnc := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc.le
  refine ⟨↑(n + 1 : ℕ) * (2 * c),
    mul_nonneg (Nat.cast_nonneg _) (by linarith), ?_⟩
  let g := (f 0 * f 1) ^ (n + 1)
  let h := (f 0 * f 2) ^ (n + 1)
  have hsame : translation (g⁻¹ * h) = (4 * (n : ℝ) + 2) * c :=
    length_same_sign hv hp hc n
  have hopp : translation (g * h) = (4 * (n : ℝ) + 4) * c :=
    length_opposite_sign hp hc n
  have hga : g (α 0) = α (↑(n + 1 : ℕ) * (2 * c)) := by
    dsimp only [g]
    rw [iter_line ha, zero_add]
  have hhb : h (β 0) = β (↑(n + 1 : ℕ) * (2 * c)) := by
    dsimp only [h]
    rw [iter_line hb, zero_add]
  have hga' : g⁻¹ (α 0) = α (-(↑(n + 1 : ℕ) * (2 * c))) := iter_line_neg ha _
  have hhb' : h⁻¹ (β 0) = β (-(↑(n + 1 : ℕ) * (2 * c))) := iter_line_neg hb _
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · rw [one_mul, ← hga, ← hhb]
    linarith [translation_le_orbit g h (α 0) (β 0)]
  · rw [one_mul, neg_one_mul, ← hga, ← hhb']
    have hle := translation_le_orbit g h⁻¹ (α 0) (β 0)
    rw [translation_flip, inv_inv] at hle
    linarith
  · rw [neg_one_mul, one_mul, ← hga', ← hhb]
    have hle := translation_le_orbit g⁻¹ h (α 0) (β 0)
    rw [inv_inv] at hle
    linarith
  · rw [neg_one_mul, ← hga', ← hhb']
    have hle := translation_le_orbit g⁻¹ h⁻¹ (α 0) (β 0)
    rw [inv_inv, translation_flip] at hle
    linarith

private theorem pair_axis (hp : Periods f c) (hc : 0 < c) {i j : Letter} (hne : i ≠ j) :
    ∃ α : ℝ → X, Axis (f i * f j) α ∧
      ∀ t : ℝ, (f i * f j) (α t) = α (t + 2 * c) := by
  have hcyc : Cyclic [i, j] := by
    simp [Cyclic, hne, Ne.symm hne]
  obtain ⟨α, ha⟩ := hp.axis hc hcyc
  have ht := hp.translation_eq hc hcyc
  simp only [eval_cons, eval_nil, mul_one] at ha ht
  refine ⟨α, ha, ?_⟩
  simpa [ht] using ha.2.2

theorem nonelementary (hv : ∀ i, f i * f i = 1)
    (hp : Periods f c) (hc : 0 < c) : Nonelementary (group f hv) := by
  obtain ⟨α, ha, ha'⟩ := pair_axis hp hc (i := 0) (j := 1) (by decide)
  obtain ⟨β, hb, hb'⟩ := pair_axis hp hc (i := 0) (j := 2) (by decide)
  exact ⟨f 0 * f 1, ⟨[0, 1], rfl, by simp⟩, f 0 * f 2, ⟨[0, 2], rfl, by simp⟩,
    α, β, ha, hb, axes_independent hv hp hc ha' hb'⟩

/-- Abstract group-action part of the refutation. Geometry has only to supply a
complete simply connected pinched metric, three involutive isometries of this
metric, and lines with the specified periods for the cyclically reduced lists. -/
theorem refute_of_periods (h₁ : CompleteSpace X) (h₂ : SimplyConnectedSpace X) (hP : Pinched X)
    (hv : ∀ i, f i * f i = 1) (hp : Periods f c) (hc : 0 < c) : ¬ Question := by
  obtain ⟨α, _⟩ := pair_axis hp hc (i := 0) (j := 1) (by decide)
  let : Nonempty X := ⟨α 0⟩
  exact Lengths.refute h₁ h₂ hP (discrete hv hp hc) (nonelementary hv hp hc) c hc
    (arithmetic hv hp hc)

end Lengths.Words
