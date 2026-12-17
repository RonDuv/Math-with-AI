import SlowGrowth.LayoutCore
import SlowGrowth.Folding

/-!
Combining the folded boxes, simultaneous selection, and layout into one track.
-/
set_option autoImplicit false
open scoped Classical
namespace SlowGrowth.Path

private theorem cmd_card : Fintype.card Cmd ≤ 1024 := by
  rw [Fintype.card_option, Fintype.card_prod, Fold.card_vectors, ZMod.card]
  decide

/-- The expected traversal estimate gives the required count of good boxes for
every short word, using the same threshold E. -/
private theorem half_of_folding {X : Type} [Fintype X] {k E : ℕ}
    (hE : 2 * (2 : ℝ)^(2*k) * ((128 : ℝ)/255)^k ≤ E)
    (t : X → List Cmd → ℕ)
    (ht : ∀ w : List Cmd, ((∑ x, t x w : ℕ) : ℝ) ≤
      (Fintype.card X : ℝ) * (((128 : ℝ)/255)^k * w.length))
    (w : List Cmd) (hw : w.length ≤ 2^(2*k)) :
    Fintype.card X ≤ 2 * (Finset.univ.filter (fun x => t x w ≤ E)).card := by
  have hw' : (w.length : ℝ) ≤ 2^(2*k) := by exact_mod_cast hw
  apply Sampling.half_of_sum (fun x => t x w)
  calc
    _ ≤ 2 * ((Fintype.card X : ℝ) * (((128 : ℝ)/255)^k * w.length)) :=
      mul_le_mul_of_nonneg_left (ht w) (by norm_num)
    _ = (Fintype.card X : ℝ) * (2 * w.length * ((128 : ℝ)/255)^k) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw' (by norm_num)) (by positivity)) hE

/-- A single fixed finite path obeys the all-word traversal estimate with
strict slack for the section entropy recurrence. -/
theorem good_track :
    ∃ (P : Track) (θ : ℝ) (C : ℕ),
      0 < θ ∧ (4*θ)^16 * (Fintype.card P.I : ℝ)^5 < 1 ∧
      ∀ w, (tau P.edge P.U w : ℝ) ≤ θ * w.length + C := by
  obtain ⟨k, L, E, θ, C, _, hL, _, hθ, hE, hs, hselect⟩ := Sampling.parameters
  obtain ⟨X, fx, nx, f, hf, hfold⟩ := folding k
  let t := fun x : X => tau (boxEdge (f x)) (2 * 2^k - 1)
  have hsel := hselect Cmd X cmd_card t (half_of_folding hE t hfold)
  obtain ⟨P, hcard, hbound⟩ := Layout.of_selected hL f hf hsel
  refine ⟨P, θ, C, hθ, ?_, hbound⟩
  rw [hcard]
  exact hs

end SlowGrowth.Path
