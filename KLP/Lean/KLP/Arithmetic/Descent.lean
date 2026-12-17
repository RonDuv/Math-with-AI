import KLP.Arithmetic.BandBasis

/-! Division on either side by the cyclic generator strictly decreases the norm. -/
noncomputable section
namespace KLP.Arithmetic
open Matrix Module
open scoped Matrix.Norms.Elementwise

def S := band 1 1

theorem left_strict (X : M) (h : X ≠ 0) : ‖X‖ < ‖S * X‖ := by
  apply lt_of_lt_of_le (lt_mul_of_one_lt_right (norm_pos_iff.mpr h) c_gt)
  apply (le_div_iff₀ c_pos).mp
  apply (Matrix.norm_le_iff (div_nonneg (norm_nonneg _) c_pos.le)).mpr
  intro i j
  apply (le_div_iff₀ c_pos).mpr
  have hu := Matrix.norm_apply_le_norm (S*X) (i := i-1) (j := j)
  rw [show (S*X) (i-1) j = c * X i j by
    rw [S, band_mul_apply, show (1:I).val = 1 from rfl, pow_one, Pi.one_apply,
      mul_one, sub_add_cancel], norm_mul, Real.norm_of_nonneg c_pos.le, mul_comm] at hu
  exact hu

theorem right_strict (X : M) (h : X ≠ 0) : ‖X‖ < ‖X * S‖ := by
  apply lt_of_lt_of_le (lt_mul_of_one_lt_right (norm_pos_iff.mpr h) c_gt)
  apply (le_div_iff₀ c_pos).mp
  apply (Matrix.norm_le_iff (div_nonneg (norm_nonneg _) c_pos.le)).mpr
  intro i j
  apply (le_div_iff₀ c_pos).mpr
  have hu := Matrix.norm_apply_le_norm (X*S) (i := i) (j := j+1)
  rw [show (X*S) i (j+1) = X i j * c by
    rw [S, mul_band_apply, show (1:I).val = 1 from rfl, pow_one, Pi.one_apply,
      mul_one, add_sub_cancel_right], norm_mul, Real.norm_of_nonneg c_pos.le] at hu
  exact hu

theorem left_cancel {X : M} (h : S * X = 0) : X = 0 := by
  by_contra hn
  have he := left_strict X hn
  rw [h, norm_zero] at he
  exact (norm_nonneg X).not_gt he

theorem right_cancel {X : M} (h : X * S = 0) : X = 0 := by
  by_contra hn
  have he := right_strict X hn
  rw [h, norm_zero] at he
  exact (norm_nonneg X).not_gt he

theorem shortest {A : M} (ha : A ∈ orderLattice) {P : M → Prop} (hp : P A) :
    ∃ X ∈ orderLattice, P X ∧ ∀ Y ∈ orderLattice, P Y → ‖X‖ ≤ ‖Y‖ := by
  let s := {Y : M | ‖Y‖ ≤ ‖A‖ ∧ Y ∈ orderLattice ∧ P Y}
  have hs : s.Finite := by
    apply (ZSpan.setFinite_inter matrixBasis (Metric.isBounded_closedBall (x := 0) (r := ‖A‖))).subset
    intro Y h
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h.1), h.2.1⟩
  obtain ⟨X, hx, hm⟩ := hs.isCompact.exists_isMinOn ⟨A, le_rfl, ha, hp⟩ continuous_norm.continuousOn
  refine ⟨X, hx.2.1, hx.2.2, ?_⟩
  intro Y hy hy'
  rcases le_total ‖A‖ ‖Y‖ with h|h
  · exact hx.1.trans h
  · exact hm ⟨h,hy,hy'⟩

theorem divide {A : M} (ha : A ∈ orderLattice)
    (hd : ∃ y ∈ D, slice 0 A = (2:ℤ) • y) :
    (∃ X ∈ orderLattice, S * X = A) ∧ (∃ Y ∈ orderLattice, Y * S = A) := by
  have exists_coef (i : I) : ∃ x ∈ D, slice i A = carry (i-1) 1 • x := by
    rw [carry_last]
    split
    · subst i
      exact hd
    · exact ⟨_, slice_mem ha i, (one_smul _ _).symm⟩
  choose x hx he using exists_coef
  have hxy (i : I) : shift 1 (shift (-1) (x i)) = x i := by
    funext u
    change x i (u + 1 + -1) = x i u
    rw [add_assoc, add_neg_cancel, add_zero]
  constructor
  · refine ⟨∑ i, band (i-1) (shift (-1) (x i)), orderLattice.sum_mem fun i _ =>
      band_mem _ (shift_mem _ _ (hx i)), ?_⟩
    rw [Finset.mul_sum]
    conv_rhs => rw [← sum_band A]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S, band_mul, carry_comm, add_sub_cancel, hxy, one_mul, ← he]
  · refine ⟨∑ i, band (i-1) (x i), orderLattice.sum_mem fun i _ => band_mem _ (hx i), ?_⟩
    rw [Finset.sum_mul]
    conv_rhs => rw [← sum_band A]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S, band_mul, sub_add_cancel, map_one, mul_one, ← he]

end KLP.Arithmetic
