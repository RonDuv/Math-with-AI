import SlowGrowth.FoldingDot

/-! The probability estimate for a single binary linear test, expressed as a sum. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Fold

abbrev Mask := {v : V // v ≠ 0}

theorem card_vectors : Fintype.card V = 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  decide

theorem card_masks : Fintype.card Mask = 255 := by
  rw [Fintype.card_subtype_compl (fun x : V => x = 0), card_vectors]
  simp

theorem masks_nonempty : Nonempty Mask :=
  Fintype.card_pos_iff.mp (by rw [card_masks]; decide)

private theorem complementary (x : Bit) :
    (if x = 1 then 1 else 0) + (if x + 1 = 1 then 1 else 0) = (1 : ℕ) := by
  revert x
  decide

/-- Pair all 256 functionals by translating by one that evaluates to 1.
Removing the zero functional leaves at most 128 successful choices. -/
theorem mask_count (v : V) :
    (∑ m : Mask, if dot m.val v = 1 then 1 else 0) ≤ (128 : ℕ) := by
  by_cases hv : v = 0
  · simp [hv, dot_zero, show (0 : Bit) ≠ 1 by decide]
  obtain ⟨z, hz⟩ := dot_exists hv
  let test (a : V) := if dot a v = 1 then (1 : ℕ) else 0
  have half : (∑ a, test a) + (∑ a, test a) = 256 := by
    have eq : (∑ a, test (a + z)) = ∑ a, test a :=
      Fintype.sum_equiv (Equiv.addRight z) _ _ (fun _ => rfl)
    conv_lhs => rhs; rw [← eq]
    rw [← Finset.sum_add_distrib]
    calc
      _ = (∑ _a : V, (1 : ℕ)) := by
        apply Fintype.sum_congr
        intro a
        dsimp [test]
        rw [dot_comm (a + z), dot_add, hz, dot_comm v]
        exact complementary _
      _ = 256 := by rw [Finset.sum_const, Finset.card_univ, card_vectors]; rfl
  have h := Fintype.sum_subtype_add_sum_subtype (fun a : V => a ≠ 0) test
  change (∑ a : Mask, test a.val) ≤ 128
  have bound : (∑ a, test a) ≤ 128 := by omega
  rw [← h] at bound
  exact le_trans (Nat.le_add_right _ _) bound

end SlowGrowth.Path.Fold
