import KLP.Haar.Rotations
import Mathlib.Analysis.Normed.Group.Constructions

/-! The sup norm on the ambient forty-nine matrix entries. -/

open KLP.Haar Set

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

abbrev Flat := Fin 7 → Fin 7 → ℝ

def flat (g : G 7) : Flat := fun i j => g i j

def size (g : G 7) : ℝ := ‖flat g‖

def inc (g : G 7) : ℝ := ‖flat g - flat 1‖

theorem flat_norm_le_iff {f : Flat} {r : ℝ} (hr : 0 ≤ r) :
    ‖f‖ ≤ r ↔ ∀ i j, |f i j| ≤ r := by
  simp only [pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs]

theorem size_le_iff {g : G 7} {r : ℝ} (hr : 0 ≤ r) :
    size g ≤ r ↔ ∀ i j, |g i j| ≤ r :=
  flat_norm_le_iff hr

theorem flat_sub_le_iff {g h : G 7} {r : ℝ} (hr : 0 ≤ r) :
    ‖flat g - flat h‖ ≤ r ↔ ∀ i j, |g i j - h i j| ≤ r :=
  flat_norm_le_iff hr

theorem inc_le_iff {g : G 7} {r : ℝ} (hr : 0 ≤ r) :
    inc g ≤ r ↔ ∀ i j, |g i j - (1 : G 7) i j| ≤ r :=
  flat_sub_le_iff hr

theorem size_nonneg (g : G 7) : 0 ≤ size g := norm_nonneg _

theorem inc_nonneg (g : G 7) : 0 ≤ inc g := norm_nonneg _

theorem entry_le (g : G 7) (i j : Fin 7) : |g i j| ≤ size g :=
  (size_le_iff (size_nonneg g)).mp le_rfl i j

theorem entry_sub_le (g h : G 7) (i j : Fin 7) :
    |g i j - h i j| ≤ ‖flat g - flat h‖ :=
  (flat_sub_le_iff (norm_nonneg _)).mp le_rfl i j

theorem entry_inc (g : G 7) (i j : Fin 7) :
    |g i j - (1 : G 7) i j| ≤ inc g :=
  entry_sub_le g 1 i j

@[simp] theorem inc_one : inc 1 = 0 := by simp [inc]

theorem size_rotation (k : rotations 7) : size k.val ≤ 1 :=
  (size_le_iff zero_le_one).mpr (rotation_entry_le k.property)

theorem size_one : size 1 ≤ 1 := size_rotation 1

theorem size_le_inc (g : G 7) : size g ≤ inc g + 1 :=
  (norm_le_norm_sub_add (flat g) (flat 1)).trans (add_le_add le_rfl size_one)

theorem size_le_two {g : G 7} (h : inc g ≤ 1) : size g ≤ 2 := by
  linarith [size_le_inc g]

theorem continuous_flat : Continuous flat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_subtype_val.matrix_elem i j

theorem continuous_size : Continuous size := continuous_flat.norm

theorem continuous_inc : Continuous inc := (continuous_flat.sub continuous_const).norm

theorem compact_size (r : ℝ) : IsCompact {g : G 7 | size g ≤ r} := by
  let K : Set (Matrix (Fin 7) (Fin 7) ℝ) := (Icc (-r) r).matrix
  have hc : IsCompact K := isCompact_Icc.matrix
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hc).of_isClosed_subset
    (isClosed_le continuous_size continuous_const) ?_
  intro g hg
  exact Set.mem_matrix.mpr fun i j => abs_le.mp ((entry_le g i j).trans hg)

theorem compact_inc (r : ℝ) : IsCompact {g : G 7 | inc g ≤ r} := by
  refine (compact_size (r+1)).of_isClosed_subset (isClosed_le continuous_inc continuous_const) ?_
  intro g hg
  exact (size_le_inc g).trans (add_le_add hg le_rfl)

private theorem abs_sum7_le {f : Fin 7 → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) :
    |∑ i, f i| ≤ 7 * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)

theorem size_mul (g h : G 7) : size (g * h) ≤ 7 * size g * size h := by
  rw [mul_assoc]
  refine (size_le_iff (by have := size_nonneg g; have := size_nonneg h; positivity)).mpr ?_
  intro i j
  change |(g.val * h.val) i j| ≤ _
  rw [Matrix.mul_apply]
  refine abs_sum7_le fun k => ?_
  rw [abs_mul]
  exact mul_le_mul (entry_le g i k) (entry_le h k j) (abs_nonneg _) (size_nonneg g)

theorem mul_left_diff (g h k : G 7) :
    ‖flat (g * h) - flat (g * k)‖ ≤ 7 * size g * ‖flat h - flat k‖ := by
  rw [mul_assoc]
  refine (flat_sub_le_iff (by have := size_nonneg g; positivity)).mpr ?_
  intro i j
  change |(g.val * h.val) i j - (g.val * k.val) i j| ≤ _
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine abs_sum7_le fun l => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (entry_le g i l) (entry_sub_le h k l j) (abs_nonneg _) (size_nonneg g)

theorem mul_right_diff (g h k : G 7) :
    ‖flat (g * k) - flat (h * k)‖ ≤ 7 * ‖flat g - flat h‖ * size k := by
  rw [mul_assoc]
  refine (flat_sub_le_iff (by have := size_nonneg k; positivity)).mpr ?_
  intro i j
  change |(g.val * k.val) i j - (h.val * k.val) i j| ≤ _
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine abs_sum7_le fun l => ?_
  rw [← sub_mul, abs_mul]
  exact mul_le_mul (entry_sub_le g h i l) (entry_le k l j) (abs_nonneg _) (norm_nonneg _)

theorem right_move (g h : G 7) :
    ‖flat (g * h) - flat g‖ ≤ 7 * size g * inc h := by
  simpa only [mul_one, inc] using mul_left_diff g h 1

theorem left_move (g h : G 7) :
    ‖flat (g * h) - flat h‖ ≤ 7 * inc g * size h := by
  simpa only [one_mul, inc] using mul_right_diff g 1 h

theorem inc_mul_inv (g h : G 7) : inc (g * h⁻¹) ≤ 7 * ‖flat g - flat h‖ * size h⁻¹ := by
  simpa only [mul_inv_cancel, inc] using mul_right_diff g h h⁻¹

theorem inc_inv_mul (g h : G 7) : inc (g⁻¹ * h) ≤ 7 * size g⁻¹ * ‖flat h - flat g‖ := by
  simpa only [inv_mul_cancel, inc] using mul_left_diff g⁻¹ h g

theorem inc_inv (g : G 7) : inc g⁻¹ ≤ 7 * size g⁻¹ * inc g := by
  simpa only [mul_one, inc, norm_sub_rev (flat 1)] using inc_inv_mul g 1

theorem inc_mul (g h : G 7) : inc (g * h) ≤ 7 * size g * inc h + inc g :=
  (norm_sub_le_norm_sub_add_norm_sub _ (flat g) _).trans (add_le_add (right_move _ _) le_rfl)

end KLP.Kernel
