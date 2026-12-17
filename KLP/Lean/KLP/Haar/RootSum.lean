import KLP.Haar.Diagonal

/-! The sum of positive roots in prefix coordinates. -/

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

theorem prefixSum_eq (v : Fin d → ℝ) {n : ℕ} (hn : n ≤ d) :
    prefixSum v n = ∑ i : Fin d, if i.val < n then v i else 0 := by
  rw [Finset.sum_fin_eq_sum_range]
  unfold prefixSum
  calc
    _ = ∑ j ∈ Finset.range n, if h : j < d then
        (if j < n then v ⟨j, h⟩ else 0) else 0 :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    _ = _ := Finset.sum_subset (Finset.range_mono hn) fun j _ h => by
      simp [show ¬ j < n from mt Finset.mem_range.mpr h]

theorem sum_extendWeight (t : Weight d) :
    ∑ i : Fin d, extendWeight t i.val = ∑ i, t i := by
  rw [Fin.sum_univ_eq_sum_range (extendWeight t) d]
  cases d with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', extendWeight_zero, add_zero, Finset.sum_fin_eq_sum_range t]
    rfl

theorem sum_extendWeight_succ (t : Weight d) :
    ∑ i : Fin d, extendWeight t (i.val + 1) = ∑ i, t i := by
  have hh := sum_height t
  simp only [height, Finset.sum_sub_distrib, sum_extendWeight] at hh
  exact sub_eq_zero.mp hh

theorem sum_roots_eq (f : Fin d → Fin d → ℝ) :
    ∑ r : Root d, f r.val.1 r.val.2 = ∑ i, ∑ j, if i < j then f i j else 0 := by
  let P (r : Fin d × Fin d) := r.1 < r.2
  let s := Finset.univ.filter (fun r : Fin d × Fin d => r.1 < r.2)
  have h : ∀ r, r ∈ s ↔ P r := by simp [s, P]
  rw [← Finset.sum_subtype s h (fun r => f r.1 r.2)]
  simp only [s, Finset.sum_filter, Fintype.sum_prod_type]

theorem sum_root_first (t : Weight d) :
    ∑ r : Root d, height t r.val.1 = ∑ i, t i := by
  rw [sum_roots_eq (fun i _ => height t i), Finset.sum_comm, ← sum_extendWeight t]
  apply Finset.sum_congr rfl
  intro j _
  rw [← prefix_height t j.val j.isLt.le, prefixSum_eq _ j.isLt.le]
  rfl

theorem sum_root_second (t : Weight d) :
    ∑ r : Root d, height t r.val.2 = -(∑ i, t i) := by
  rw [sum_roots_eq (fun _ j => height t j), ← sum_extendWeight_succ t,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← prefix_height t (i.val + 1) i.isLt, prefixSum_eq _ i.isLt,
    ← add_eq_zero_iff_eq_neg, ← Finset.sum_add_distrib]
  apply Eq.trans _ (sum_height t)
  exact Finset.sum_congr rfl fun j _ => by
    by_cases h : i < j
    · simp [h, show ¬ j.val < i.val + 1 by omega]
    · simp [h, show j.val < i.val + 1 by omega]

theorem sum_roots (t : Weight d) :
    ∑ r : Root d, (height t r.val.1 - height t r.val.2) = delta t := by
  rw [Finset.sum_sub_distrib, sum_root_first, sum_root_second, sub_neg_eq_add, delta, two_mul]

theorem prod_first_diag (p : positive d) :
    ∏ r : Root d, p.val r.val.1 r.val.1 = Real.exp (∑ i, weight p i) := by
  rw [← sum_root_first, Real.exp_sum]
  exact Finset.prod_congr rfl fun r _ => (a_weight_diag p r.val.1).symm.trans (a_diag _ _)

theorem prod_second_diag (p : positive d) :
    ∏ r : Root d, p.val r.val.2 r.val.2 = Real.exp (-(∑ i, weight p i)) := by
  rw [← sum_root_second, Real.exp_sum]
  exact Finset.prod_congr rfl fun r _ => (a_weight_diag p r.val.2).symm.trans (a_diag _ _)

end KLP.Haar
