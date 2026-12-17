import Problem

/-! The subgroup closure in the target is the closed upper triangular subgroup.
In particular no positivity condition on diagonal entries is imposed. -/

open Set Topology
open scoped QuotientGroup

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

/-- The literal determinant-one upper triangular subgroup. -/
def upper (d : ℕ) : Subgroup (G d) where
  carrier := {g | g.val.IsUpperTriangular}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' {a b} ha hb :=
    Matrix.BlockTriangular.mul (show a.val.IsUpperTriangular from ha)
      (show b.val.IsUpperTriangular from hb)
  inv_mem' {g} hg := by
    change (g⁻¹).val.IsUpperTriangular
    let _ : Invertible g.val := Matrix.invertibleOfIsUnitDet _
      (by rw [g.det_coe]; exact isUnit_one)
    have hinv : g.val⁻¹ = (g⁻¹).val := Matrix.inv_eq_left_inv
      (show (g⁻¹).val * g.val = 1 from congrArg (fun x : G d => x.val) (inv_mul_cancel g))
    rw [← hinv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

theorem parabolic_eq (d : ℕ) : parabolic d = upper d := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    exact fun _ h _ _ hij => h _ _ hij
  · intro g hg
    apply Subgroup.subset_closure
    exact fun _ _ hij => hg hij

theorem mem_parabolic (g : G d) :
    g ∈ parabolic d ↔ ∀ i j : Fin d, j < i → g i j = 0 := by
  rw [parabolic_eq]
  exact ⟨fun h _ _ hij => h hij, fun h _ _ hij => h _ _ hij⟩

theorem parabolic_closed (d : ℕ) : IsClosed (parabolic d : Set (G d)) := by
  rw [parabolic_eq]
  exact (isClosed_setOfPred_blockTriangular (R := ℝ) (b := (id : Fin d → Fin d))).preimage
    (show Continuous (fun k : G d => k.val) from continuous_subtype_val)

/-- Hausdorffness follows from the closed equivalence relation and the open projection. -/
theorem flags_t2 (d : ℕ) : T2Space (Flags d) := by
  apply (t2Space_iff_of_isOpenQuotientMap
    (QuotientGroup.isOpenQuotientMap_mk (N := parabolic d))).mpr
  simp only [QuotientGroup.eq]
  exact (parabolic_closed d).preimage (continuous_fst.inv.mul continuous_snd)

theorem diagonal_mul {a b : G d} (ha : a ∈ parabolic d) (hb : b ∈ parabolic d)
    (i : Fin d) : (a * b) i i = a i i * b i i := by
  change (a.val * b.val) i i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases hji.lt_or_gt with h | h
    · rw [show a.val i j = 0 from (mem_parabolic a).mp ha _ _ h, zero_mul]
    · rw [show b.val j i = 0 from (mem_parabolic b).mp hb _ _ h, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem diagonal_ne_zero {g : G d} (hg : g ∈ parabolic d) (i : Fin d) : g i i ≠ 0 := by
  rw [parabolic_eq] at hg
  exact (Matrix.IsUpperTriangular.det_ne_zero_iff
    (show g.val.IsUpperTriangular from hg)).mp g.det_ne_zero i

/-- The positive diagonal subgroup used for unique QR coordinates. -/
def positive (d : ℕ) : Subgroup (G d) where
  carrier := {g | g ∈ parabolic d ∧ ∀ i, 0 < g i i}
  one_mem' := ⟨(parabolic d).one_mem, by
    intro i
    change 0 < (1 : Matrix (Fin d) (Fin d) ℝ) i i
    simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(parabolic d).mul_mem ha.1 hb.1, fun i => ?_⟩
    rw [diagonal_mul ha.1 hb.1]
    exact mul_pos (ha.2 i) (hb.2 i)
  inv_mem' {g} hg := by
    have hi := (parabolic d).inv_mem hg.1
    refine ⟨hi, fun i => ?_⟩
    apply pos_of_mul_pos_left _ (hg.2 i).le
    rw [← diagonal_mul hi hg.1, inv_mul_cancel]
    change 0 < (1 : Matrix (Fin d) (Fin d) ℝ) i i
    simp

theorem mem_positive (g : G d) :
    g ∈ positive d ↔ g ∈ parabolic d ∧ ∀ i, 0 < g i i := Iff.rfl

theorem mem_positive_nonneg (g : G d) :
    g ∈ positive d ↔ g ∈ parabolic d ∧ ∀ i, 0 ≤ g i i :=
  ⟨fun h => ⟨h.1, fun i => (h.2 i).le⟩,
    fun h => ⟨h.1, fun i => lt_of_le_of_ne (h.2 i) (diagonal_ne_zero h.1 i).symm⟩⟩

theorem positive_closed (d : ℕ) : IsClosed (positive d : Set (G d)) := by
  have hval : Continuous (fun k : G d => k.val) := continuous_subtype_val
  have heq : (positive d : Set (G d)) =
      (parabolic d : Set (G d)) ∩ ⋂ i, {g : G d | 0 ≤ g i i} := by
    ext g
    simp only [SetLike.mem_coe, mem_positive_nonneg, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact (parabolic_closed d).inter (isClosed_iInter fun i =>
    isClosed_le continuous_const (hval.matrix_elem i i))

end KLP.Haar
