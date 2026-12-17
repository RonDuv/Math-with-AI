import SlowGrowth.Track
import SlowGrowth.Sampling

/-!
Arranging the sampled boxes along a single path. Use the same concatenation
argument twice, first for boxes in a block and then for blocks in the track.
-/
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Layout

/-- Prescribe the first b entries of each successive row in a single label array.
There is no condition on the labels beyond the specified rows except nonvanishing. -/
private theorem concatenate {m : ℕ} (b : ℕ) (f : Fin m → ℕ → V)
    (hf : ∀ j x, f j x ≠ 0) :
    ∃ label : ℕ → V, (∀ i, label i ≠ 0) ∧
      ∀ j : Fin m, ∀ x < b, label (b * j.val + x) = f j x := by
  have pick (i : ℕ) : ∃ v : V, v ≠ 0 ∧
      ∀ j : Fin m, ∀ x < b, b * j.val + x = i → v = f j x := by
    by_cases h : ∃ j : Fin m, ∃ x < b, b * j.val + x = i
    · obtain ⟨j, x, hx, he⟩ := h
      refine ⟨f j x, hf j x, ?_⟩
      intro j' x' hx' he'
      have hj : j = j' := by
        apply Fin.ext
        rcases lt_trichotomy j.val j'.val with hlt | heq | hgt
        · have hle := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hlt)
          rw [Nat.mul_succ] at hle
          omega
        · exact heq
        · have hle := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hgt)
          rw [Nat.mul_succ] at hle
          omega
      subst j'
      exact congrArg (f j) (by omega)
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · intro hz
        exact (by decide : (1 : Bit) ≠ 0) (congrFun hz 0)
      · intro j x hx he
        exact (h ⟨j, x, hx, he⟩).elim
  choose label hvalid hlabel using pick
  exact ⟨label, hvalid, fun j x hx => hlabel _ j x hx rfl⟩

private theorem row_bound {m : ℕ} (b : ℕ) (j : Fin m) : b * j.val + b ≤ b * m := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ j.isLt

private theorem row_even {b : ℕ} (hb : b % 2 = 0) (j : ℕ) : (b * j) % 2 = 0 := by
  rw [Nat.mul_mod, hb]
  simp

/-- Each box begins at an even offset in its block. -/
private theorem make_block {L r : ℕ} (hr : 2 ≤ r) (heven : r % 2 = 0)
    (f : Fin L → ℕ → V) (hf : ∀ l x, f l x ≠ 0) :
    ∃ block : ℕ → V, (∀ i, block i ≠ 0) ∧
      ∀ l : Fin L, IsPart (boxEdge block) (r * L - 1) (boxEdge (f l)) (r * l.val) (r - 1) := by
  obtain ⟨block, hvalid, hlabel⟩ := concatenate r f hf
  refine ⟨block, hvalid, ?_⟩
  intro l
  have hbound := row_bound r l
  refine ⟨by omega, by omega, ?_⟩
  intro a x hx
  have hp := row_even heven l.val
  have he := hlabel l x (by omega)
  cases a <;> simp only [boxEdge, he]
  · omega
  · exact and_congr (by omega) Iff.rfl

/-- Start the blocks at slot 1. Their edges never include the exceptional final gate. -/
private theorem make_track {M b : ℕ} (hM : 0 < M) (hb : 2 ≤ b) (heven : b % 2 = 0)
    (f : Fin M → ℕ → V) (hf : ∀ j x, f j x ≠ 0) :
    ∃ P : Track, P.U = b * M + 2 ∧
      ∀ j : Fin M, IsPart P.edge P.U (boxEdge (f j)) (1 + b * j.val) (b - 1) := by
  obtain ⟨label, hvalid, hlabel⟩ := concatenate b f hf
  have hsize : 2 ≤ b * M := by
    simpa using Nat.mul_le_mul hb (show 1 ≤ M from hM)
  let P : Track := {
    U := b * M + 2
    large := by omega
    par := by have := row_even heven M; omega
    label := fun i => label (i - 1)
    valid := fun _ => hvalid _
  }
  refine ⟨P, rfl, ?_⟩
  intro j
  have hU : P.U = b * M + 2 := rfl
  have hbound := row_bound b j
  refine ⟨by omega, by omega, ?_⟩
  intro a x hx
  have hp := row_even heven j.val
  cases a with
  | none =>
    simp only [Track.edge, boxEdge]
    omega
  | some h =>
    have hg : P.gate (1 + b * j.val + x) h = dot (f j x) h.1 := by
      rw [Track.gate, ite_eq_right (by omega)]
      change dot (label (1 + b * j.val + x - 1)) h.1 = _
      rw [show 1 + b * j.val + x - 1 = b * j.val + x by omega, hlabel j x (by omega)]
    simp only [Track.edge, boxEdge, hg]
    exact and_congr (by omega) Iff.rfl

/-- A selected array of boxes supplies a track obeying the same uniform bound. -/
theorem of_selected {X : Type} {k L E C : ℕ} {θ : ℝ} (hL : 0 < L)
    (f : X → ℕ → V) (hf : ∀ s x, f s x ≠ 0)
    (hsel : Sampling.Selected Cmd X k L E θ C
      (fun s => tau (boxEdge (f s)) (2 * 2^k - 1))) :
    ∃ P : Track, Fintype.card P.I = 2 * 2^k * L * 2^(2*k) + 3 ∧
      ∀ w, (tau P.edge P.U w : ℝ) ≤ θ * w.length + C := by
  let r : ℕ := 2 * 2^k
  let M : ℕ := 2^(2*k)
  have hM : 0 < M := pow_pos (by decide) _
  have hr : 2 ≤ r := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := k))
  have heven : r % 2 = 0 := row_even (by decide : 2 % 2 = 0) _
  have hb : 2 ≤ r * L := by simpa using Nat.mul_le_mul hr (show 1 ≤ L from hL)
  obtain ⟨s, hs⟩ := hsel
  choose block hvalid hbox using fun j : Fin M =>
    make_block hr heven (fun l : Fin L => f (s j l)) (fun _ x => hf _ x)
  obtain ⟨P, hU, hblock⟩ := make_track hM hb (row_even heven L) block hvalid
  refine ⟨P, ?_, ?_⟩
  · change Fintype.card (Fin (P.U + 1)) = r * L * M + 3
    rw [Fintype.card_fin, hU]
  let B := fun (j : Fin M) => tau (boxEdge (block j)) (r * L - 1)
  have hsum := hs B
    (fun j l w => tau_part (box_matching (block j)) (hbox j l) w)
    (fun j u v => by
      have h := tau_append (box_matching (block j)) (by omega : 0 < r * L - 1) u v
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r * L)] at h
      exact h)
    (fun _ _ => tau_le_length _ _ _)
  intro w
  have hcomp : M * tau P.edge P.U w ≤ ∑ j, B j w := by
    have h : ∑ _j : Fin M, tau P.edge P.U w ≤ ∑ j, B j w :=
      Finset.sum_le_sum fun j _ => tau_part P.matching (hblock j) w
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  have hcomp' : (2 : ℝ)^(2*k) * tau P.edge P.U w ≤ ((∑ j, B j w : ℕ) : ℝ) := by
    unfold M at hcomp
    exact_mod_cast hcomp
  exact le_of_mul_le_mul_left (hcomp'.trans (hsum w)) (pow_pos (by norm_num) _)

end SlowGrowth.Path.Layout
