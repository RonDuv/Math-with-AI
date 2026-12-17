import SlowGrowth.FoldingHit

/-! Iterating the folding estimate over a finite product of mask choices. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path

/-- A finite distribution on boxes with 2 * 2^k slots. The same distribution
works simultaneously for every command list. -/
theorem folding (k : ℕ) :
    ∃ (X : Type) (_inst : Fintype X) (_ : Nonempty X) (f : X → ℕ → V),
      (∀ x i, f x i ≠ 0) ∧
      ∀ w : List Cmd, ((∑ x, tau (boxEdge (f x)) (2 * 2^k - 1) w : ℕ) : ℝ) ≤
        (Fintype.card X : ℝ) * (((128:ℝ)/255)^k * w.length) := by
  induction k with
  | zero =>
    obtain ⟨m⟩ := Fold.masks_nonempty
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ => m.val, fun _ _ => m.property, ?_⟩
    intro w
    simpa using Fold.tau_bound (boxEdge fun _ => m.val) 1 w
  | succ k ih =>
    obtain ⟨X, fx, nx, f, hf, h⟩ := ih
    let U := 2 * 2^k - 1
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    have hU : U % 2 = 1 := by unfold U; omega
    have hnext : 2 * 2^(k+1) - 1 = 2 * U + 1 := by unfold U; rw [pow_succ]; omega
    let _ := Fold.masks_nonempty
    refine ⟨X × Fold.Mask, inferInstance, inferInstance,
      fun x => Fold.join (f x.1) U x.2.val,
      fun x i => Fold.join_ne (hf x.1) x.2.property U i, ?_⟩
    intro w
    rw [hnext]
    have hs :
        (∑ x : X × Fold.Mask, tau (boxEdge (Fold.join (f x.1) U x.2.val)) (2 * U + 1) w) ≤
        128 * (∑ x, tau (boxEdge (f x)) U w) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => Fold.join_sum (f x) hU w
    calc
      _ ≤ 128 * ((∑ x, tau (boxEdge (f x)) U w : ℕ) : ℝ) := by exact_mod_cast hs
      _ ≤ 128 * ((Fintype.card X : ℝ) * (((128:ℝ)/255)^k * w.length)) :=
        mul_le_mul_of_nonneg_left (h w) (by norm_num)
      _ = _ := by
        rw [Fintype.card_prod, Fold.card_masks, pow_succ]
        push_cast
        ring

end SlowGrowth.Path
