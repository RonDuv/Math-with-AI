import KLP.Rows.Cholesky
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi

/-! The weighted row-volume majorant at a new column has a separate
integrable factor for each coordinate. -/
open KLP.Haar Matrix MeasureTheory
set_option autoImplicit false
noncomputable section
namespace KLP.Rows

variable {d : ℕ}

theorem row_step {j : Fin d} {v : NCoords d} (hv : Before v j.val)
    (y : Fin j.val → ℝ) (i : Fin (d-1)) :
    2 * rows v i + (if h : i.val < j.val then Real.log (1 + y ⟨i.val,h⟩ ^ 2) else 0) ≤
    2 * rows (append j v (change j v *ᵥ y)) i := by
  rw [← Real.exp_le_exp, Real.exp_add, ← gram_rows, ← gram_rows]
  split
  · rename_i h
    have he := gram_new hv y (show i.val + 1 ≤ j.val from h)
    rw [he, Real.exp_log (by positivity)]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
      (by rw [gram_rows]; exact (Real.exp_pos _).le)
    exact Finset.single_le_sum (f := fun k : Fin (i.val+1) =>
      y (Fin.castLE h k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (Fin.last i.val))
  · rename_i h
    rw [(hv.mono (show j.val ≤ i.val + 1 by omega)).det,
      ((hv.append _).mono (show j.val + 1 ≤ i.val + 1 by omega)).det, Real.exp_zero, mul_one]

theorem delta_step {j : Fin d} {v : NCoords d} (hv : Before v j.val) (y : Fin j.val → ℝ) :
    delta (rows v) + (∑ i, Real.log (1 + y i ^ 2)) ≤
      delta (rows (append j v (change j v *ᵥ y))) := by
  have hf : (∑ i, Real.log (1 + y i ^ 2)) =
      ∑ i : Fin (d-1), if h : i.val < j.val then Real.log (1 + y ⟨i.val,h⟩ ^ 2) else 0 := by
    rw [← sum_first (show j.val ≤ d-1 by omega) _
      (fun k hk => by rw [dite_eq_right (not_lt.mpr hk)])]
    simp
  rw [hf, delta, delta, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => row_step hv y i

def columnDensity (c : ℝ) {n : ℕ} (y : Fin n → ℝ) :=
  ∏ i, (1 + ‖y i‖ ^ 2) ^ (-c)

theorem column_pos {n : ℕ} (c : ℝ) (y : Fin n → ℝ) : 0 < columnDensity c y :=
  Finset.prod_pos (fun _ _ => Real.rpow_pos_of_pos (by positivity) _)

theorem integrable_column {c : ℝ} (hc : 1/2 < c) (n : ℕ) :
    Integrable (columnDensity c (n := n)) := by
  have hI : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-c)) := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < 2*c := by
      rw [Module.finrank_self, Nat.cast_one]
      linarith
    simpa only [show -(2*c)/2 = -c by ring] using
      (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) hdim)
  exact Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ (x : ℝ) =>
    (1 + ‖x‖ ^ 2) ^ (-c)) (fun _ => hI)

theorem column_exp {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    columnDensity c y = Real.exp (-c * ∑ i, Real.log (1 + y i ^ 2)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, Real.rpow_def_of_pos (by positivity), mul_comm]

def rowDensity (c : ℝ) (v : NCoords d) := Real.exp (-c * delta (rows v))

theorem continuous_rowDensity (d : ℕ) (c : ℝ) : Continuous (rowDensity c (d := d)) :=
  (continuous_const.mul ((continuous_delta d).comp (continuous_rows d))).rexp

theorem density_step {j : Fin d} {v : NCoords d} (hv : Before v j.val)
    {c : ℝ} (hc : 0 ≤ c) (y : Fin j.val → ℝ) :
    rowDensity c (append j v (change j v *ᵥ y)) ≤ rowDensity c v * columnDensity c y := by
  rw [rowDensity, rowDensity, column_exp, ← Real.exp_add, ← mul_add, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (delta_step hv y) (neg_nonpos.mpr hc)

end KLP.Rows
