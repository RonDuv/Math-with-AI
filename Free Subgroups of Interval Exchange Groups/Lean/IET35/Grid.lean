import IET35.Book
import IET35.Free
import IET35.Means
import IET35.TowerDefs

/-!
Produce a small grid in an invariant mean. Large jumps of its distribution
function can occur. It suffices to control all cells meeting a large set of
points whose first q iterates are distinct. No length bound is needed on
the auxiliary power with exponent q!.
-/
set_option autoImplicit false
noncomputable section
namespace IET35.Grid
open Classical Finset Entropy

variable {x y : Point} {ρ : Action} {μ : Mean} {u : Word} {q : ℕ}

private theorem separation (v : Finset ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ v, z ≠ 0 → ε ≤ |z| := by
  induction v using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨ε, hε, hz⟩ := ih
    by_cases ha : a = 0
    · refine ⟨ε, hε, ?_⟩
      intro z h hne
      exact hz z ((mem_insert.mp h).resolve_left (fun e => hne (e.trans ha))) hne
    refine ⟨min ε |a|, lt_min hε (abs_pos.mpr ha), ?_⟩
    intro z h hne
    rcases mem_insert.mp h with rfl|h
    · exact min_le_right ..
    · exact (min_le_left ..).trans (hz z h hne)

private theorem mesh {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Point, ∀ ⦃x y : Point⦄, Same s x y → |x.val - y.val| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let m : ℝ := n + 1
  have hm : 0 < m := by unfold m; positivity
  let a (x : Point) := ⌊m * x.val⌋₊
  have ha (x : Point) : a x < n+1 := by
    apply (Nat.floor_lt (mul_nonneg hm.le x.property.1)).mpr
    rw [Nat.cast_add, Nat.cast_one]
    exact (mul_lt_mul_of_pos_left x.property.2 hm).trans_eq (mul_one _)
  let p (i : Fin (n+1)) : Point :=
    ⟨i.val / m, div_nonneg (Nat.cast_nonneg _) hm.le, (div_lt_one hm).mpr
      (by unfold m; exact_mod_cast i.isLt)⟩
  let s := univ.image p
  have low {x y : Point} (h : Same s x y) : (a x : ℝ) ≤ m * y.val := by
    let i : Fin (n+1) := ⟨a x, ha x⟩
    have hx : p i ≤ x := by
      change (a x : ℝ) / m ≤ x.val
      rw [div_le_iff₀ hm, mul_comm]
      exact Nat.floor_le (mul_nonneg hm.le x.property.1)
    have hy : (a x : ℝ) / m ≤ y.val := (h _ (mem_image_of_mem p (mem_univ i))).mp hx
    rwa [div_le_iff₀ hm, mul_comm] at hy
  have aux {x y : Point} (h : Same s x y) : x.val - y.val < ε := by
    refine lt_trans ?_ hn
    change x.val - y.val < 1 / m
    rw [lt_div_iff₀ hm]
    have hi : m * x.val < (a x : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith [low h]
  exact ⟨s, fun _ _ h => abs_lt.mpr ⟨by linarith [aux h.symm], aux h⟩⟩

theorem stable (ρ : Action) (u : Word) (q : ℕ) :
    ∀ x ∈ mov ρ (u ^ q.factorial), ρ u x ∈ mov ρ (u ^ q.factorial) := by
  intro x hx h
  apply hx
  apply (ρ u).injective
  change ρ u (ρ (u ^ q.factorial) x) = ρ u x
  rw [← Equiv.Perm.mul_apply, ← map_mul, ← pow_succ', pow_succ, map_mul, Equiv.Perm.mul_apply]
  exact h

theorem pow_fixes_of_fixes {v : Word} (hx : ρ v x = x) (n : ℕ) :
    ρ (v ^ n) x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, map_mul, Equiv.Perm.mul_apply, hx, ih]

private theorem avoids {r : ℕ} (hr : 0 < r) (hrq : r ≤ q)
    (hx : x ∈ mov ρ (u ^ q.factorial)) : ρ (u ^ r) x ≠ x := by
  obtain ⟨n, hn⟩ := Nat.dvd_factorial hr hrq
  intro he
  apply hx
  rw [hn, pow_mul]
  exact pow_fixes_of_fixes he n

/-- Every sufficiently fine cell meeting the active set has q disjoint images. -/
theorem small_cell (B : Book ρ) (hi : Invariant μ ρ) (u : Word) (hq : 0 < q) :
    ∃ s : Finset Point, ∀ x ∈ mov ρ (u ^ q.factorial),
      μ {y | Same s x y} ≤ 1 / (q : ℝ) := by
  let v := u ^ q.factorial
  obtain ⟨ε, hε, he⟩ := separation (B.offsets (q * wl u))
  obtain ⟨r, hr⟩ := mesh hε
  let s := B.cuts v ∪ r
  refine ⟨s, ?_⟩
  intro x hx
  let A := {y | Same s x y}
  have hmov (y : Point) (hy : y ∈ A) : y ∈ mov ρ v := by
    have h := B.correct v (same_mono (subset_union_left ..) hy)
    intro heq
    exact hx (shift_eq_zero_iff.mp (h.trans (shift_eq_zero_iff.mpr heq)))
  let F (i : ℕ) := ρ (u ^ i) '' A
  have hd {i j : ℕ} (hij : i < j) (hj : j < q) : Disjoint (F i) (F j) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    have he' : ρ (u ^ (j-i)) z = y := by
      apply (ρ (u ^ i)).injective
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← pow_add, Nat.add_sub_of_le hij.le]
      exact heq
    have hne : shift (ρ (u ^ (j-i))) z ≠ 0 :=
      mt shift_eq_zero_iff.mp (avoids (by omega) (show j-i ≤ q by omega) (hmov z hz))
    have hb := he _ (B.has_offset (u ^ (j-i)) _ ((wl_pow_le ..).trans
      (Nat.mul_le_mul_right _ (show j-i ≤ q by omega))) z) hne
    rw [shift, he'] at hb
    have eq : Same s y z := (Same.symm hy).trans hz
    exact (hr (same_mono (subset_union_right ..) eq)).not_ge hb
  have hdis : ∀ i ∈ range q, ∀ j ∈ range q, i ≠ j → Disjoint (F i) (F j) := by
    intro i hi' j hj hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hd h (mem_range.mp hj)
    · exact (hd h (mem_range.mp hi')).symm
  have hle := μ.le_one (⋃ i ∈ range q, F i)
  rw [μ.biUnion _ _ hdis] at hle
  simp only [F, hi.image, sum_const, card_range, nsmul_eq_mul] at hle
  rw [le_div_iff₀ (by positivity : 0 < (q : ℝ)), mul_comm]
  exact hle

/-- Select a cell representative that is its left endpoint. -/
theorem reps (s : Finset Point) :
    ∃ r : Point → Point, Monotone r ∧
      (∀ x, r x ∈ starts s ∧ r x ≤ x ∧ Same s (r x) x) := by
  choose r hr using cell_exists s
  refine ⟨r, ?_, fun x => ⟨(hr x).1, (hr x).2.1, same_of_cell (hr x).2.1 (hr x).2.2⟩⟩
  intro x y hxy
  rcases mem_insert.mp (hr x).1 with h|h
  · rw [h]
    exact (r y).property.1
  · exact (same_of_cell (hr y).2.1 (hr y).2.2 (r x) h).mpr ((hr x).2.1.trans hxy)

/-- A nondecreasing coloring which is constant on existing cells needs no
more cuts than colors, even if its original description used many cells. -/
private theorem compact_cuts {s : Finset Point} {r : Point → Point}
    (hr : ∀ x, r x ∈ starts s ∧ r x ≤ x ∧ Same s (r x) x)
    {m : ℕ} (b : Point → Fin m) (hb : Monotone b) :
    ∃ g : Finset Point, g.card ≤ m ∧ OnCells g (fun x => b (r x)) := by
  let g := (starts s).filter (fun a => ∀ z ∈ starts s, b z = b a → a ≤ z)
  have bound : g.card ≤ m := by
    have h : Set.InjOn b (↑g : Set Point) := by
      intro x hx y hy e
      obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
      obtain ⟨hy₁, hy₂⟩ := mem_filter.mp hy
      exact le_antisymm (hx₂ y hy₁ e.symm) (hy₂ x hx₁ e)
    exact (card_le_card_of_injOn b (t := univ) (fun _ _ => mem_univ _) h).trans_eq
      (by simp)
  have aux {x y : Point} (h : Same g x y) : b (r x) ≤ b (r y) := by
    let t := (starts s).filter (fun z => b z = b (r x))
    have ht : t.Nonempty := ⟨r x, mem_filter.mpr ⟨(hr x).1, rfl⟩⟩
    let a := t.min' ht
    have ha : a ∈ t := min'_mem ..
    obtain ⟨hs, he⟩ := mem_filter.mp ha
    have hag : a ∈ g := by
      refine mem_filter.mpr ⟨hs, fun z hz e => ?_⟩
      exact min'_le _ _ (mem_filter.mpr ⟨hz, e.trans he⟩)
    have hax : a ≤ x :=
      (min'_le _ _ (show r x ∈ t from mem_filter.mpr ⟨(hr x).1, rfl⟩)).trans (hr x).2.1
    have hay := (h a hag).mp hax
    rw [← he]
    apply hb
    rcases mem_insert.mp hs with h0|h₁
    · rw [h0]
      exact (r y).property.1
    · exact ((hr y).2.2 a h₁).mpr hay
  exact ⟨g, bound, fun _ _ h => le_antisymm (aux h) (aux h.symm)⟩

/-- Group consecutive cells by the sum of their lower and upper cumulative
masses. If the group contains two distinct cells then its entire mass is
at most the variation of this sum. -/
theorem coarsen {s : Finset Point} {A : Set Point} (hq : 0 < q)
    (hs : ∀ x ∈ A, μ {y | Same s x y} ≤ 1 / (q : ℝ)) :
    ∃ (g : Finset Point) (c : Point → Fin (5*q+1)),
      g.card ≤ 5*q ∧ OnCells g c ∧
      ∀ x ∈ A, μ {y | c y = c x} ≤ 2 / (q : ℝ) := by
  obtain ⟨r, -, hr⟩ := reps s
  let lo (a : Point) := {y | r y < a}
  let up (a : Point) := {y | r y ≤ a}
  let v (a : Point) : ℝ := (q : ℝ) * (μ (lo a) + μ (up a))
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hnv (a : Point) : 0 ≤ v a :=
    mul_nonneg hq'.le (add_nonneg (μ.nonneg _) (μ.nonneg _))
  have hv (a : Point) : v a ≤ (2:ℝ) * q := by
    unfold v
    nlinarith [μ.le_one (lo a), μ.le_one (up a)]
  let b (a : Point) : Fin (2*q+1) :=
    ⟨⌊v a⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by push_cast; exact hv a))⟩
  have hb : Monotone b := by
    intro a a' h
    apply Fin.le_def.mpr
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (add_le_add
      (μ.mono (fun _ hz => lt_of_lt_of_le hz h)) (μ.mono (fun _ hz => le_trans hz h))) hq'.le
  obtain ⟨g, hg, hc⟩ := compact_cuts hr b hb
  let c (x : Point) : Fin (5*q+1) := ⟨(b (r x)).val, (b (r x)).isLt.trans_le (by omega)⟩
  have ec (x y : Point) : c x = c y ↔ b (r x) = b (r y) := by
    rw [Fin.ext_iff, Fin.ext_iff]
  refine ⟨g, c, by omega, fun _ _ h => (ec ..).mpr (hc h), ?_⟩
  intro x hx
  let t := (starts s).filter (fun z => b z = b (r x))
  have hm {y : Point} (he : c y = c x) : r y ∈ t :=
    mem_filter.mpr ⟨(hr y).1, (ec ..).mp he⟩
  have hne : t.Nonempty := ⟨r x, hm rfl⟩
  let a := t.min' hne
  let z := t.max' hne
  have ha : a ∈ t := min'_mem ..
  have hz : z ∈ t := max'_mem ..
  have bounds {y : Point} (he : c y = c x) : a ≤ r y ∧ r y ≤ z :=
    ⟨min'_le _ _ (hm he), le_max' _ _ (hm he)⟩
  by_cases he : a = z
  · have hc' (y : Point) (e : c y = c x) : r y = z :=
      le_antisymm (bounds e).2 (he ▸ (bounds e).1)
    have sub : {y | c y = c x} ⊆ {y | Same s x y} := by
      intro y e
      have hi := (hr x).2.2
      rw [hc' x rfl, ← hc' y e] at hi
      exact hi.symm.trans (hr y).2.2
    exact (μ.mono sub).trans ((hs x hx).trans (by gcongr; norm_num))
  have hlt : a < z := lt_of_le_of_ne (le_max' _ _ ha) he
  have hsub : {y | c y = c x} ⊆ up z \ lo a := by
    intro y hy
    exact ⟨(bounds hy).2, (bounds hy).1.not_gt⟩
  have e : ⌊v a⌋₊ = ⌊v z⌋₊ := congrArg Fin.val
    ((mem_filter.mp ha).2.trans (mem_filter.mp hz).2.symm)
  have ev : v z < v a + 1 := by
    have h := Nat.floor_le (hnv a)
    rw [e] at h
    linarith [Nat.lt_floor_add_one (v z)]
  have hup : μ (up a) ≤ μ (lo z) := μ.mono (fun _ hy => lt_of_le_of_lt hy hlt)
  apply (μ.mono hsub).trans
  rw [μ.diff (show lo a ⊆ up z from fun _ hy => le_trans (le_of_lt hy) hlt.le)]
  rw [le_div_iff₀ hq']
  unfold v at ev
  nlinarith

end IET35.Grid

namespace IET35

theorem fine_grid {ρ : Action} (B : Book ρ) {μ : Mean} (hi : Invariant μ ρ)
    (hg : Gap μ ρ) {u : Word} (hu : u ≠ 1) {t : ℕ} (ht : 0 < t) :
    FineGrid μ ρ u t := by
  let q := t^16
  have hq : 0 < q := pow_pos ht _
  obtain ⟨s, hs⟩ := Grid.small_cell B hi u hq
  obtain ⟨g, c, hbound, hcell, hmass⟩ := Grid.coarsen hq hs
  refine ⟨g, c, mov ρ (u ^ q.factorial), hbound, hcell, ?_, ?_, Grid.stable ρ u q, ?_⟩
  · intro x hx he
    exact hx (Grid.pow_fixes_of_fixes he _)
  · exact hg _ (word_pow_ne_one hu (Nat.factorial_pos _).ne')
  · simpa only [q, Nat.cast_pow] using hmass

end IET35
