import KLP.Returns.Gauss
import KLP.Kernel.Triangular

/-! The two scalars of the leading triangular block and the signed clock. -/
noncomputable section
open KLP.Haar KLP.Kernel KLP.Spectral KLP.Shell
open scoped KLP.Haar.Borel

namespace KLP.Returns

def ratio (p : P) : ℝ := p.val 1 1 / p.val 0 0

def shear (p : P) : ℝ := p.val 0 1 / p.val 0 0

def phaseTime (p : P) (v : ℝ) : ℝ := ratio p * v / (1 + shear p * v)

theorem ratio_pos (p : P) : 0 < ratio p :=
  div_pos (p.property.2 1) (p.property.2 0)

theorem ratio_continuous : Continuous ratio := by
  have hc : Continuous (fun p : P ↦ p.val.val) := continuous_subtype_val.comp continuous_subtype_val
  exact (hc.matrix_elem 1 1).div (hc.matrix_elem 0 0) fun p ↦ (p.property.2 0).ne'

theorem ratio_exp (p : P) :
    ratio p = Real.exp (height (weight p) 1 - height (weight p) 0) := by
  rw [Real.exp_sub, ← a_diag, ← a_diag, a_weight_diag, a_weight_diag]
  rfl

theorem shear_eq (p : P) : shear p = nAfter p lead := by
  have he := congrArg (fun q : P ↦ q.val 0 1) (a_nAfter p)
  change ((a (weight p)).val.val * (unipotent (nAfter p)).val.val) 0 1 = p.val 0 1 at he
  rw [a_val, Matrix.diagonal_mul, ← a_diag, a_weight_diag] at he
  have hn : (unipotent (nAfter p)).val.val 0 1 = nAfter p lead :=
    congrFun (entries_unipotent (nAfter p)) lead
  rw [shear, ← he, hn, mul_div_cancel_left₀ _ (p.property.2 0).ne']

theorem shear_defect (p : P) : |shear p| ≤ Real.exp (defect p) := by
  rw [shear_eq]
  exact coordinate_le _ _

theorem inverse_leading (p : P) : (p.val 0 0)⁻¹ = p.val⁻¹ 0 0 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← diagonal_mul p.property.1 ((positive 7).inv_mem p.property).1, mul_inv_cancel]
  exact Matrix.one_apply_eq _

theorem leading_le {p : P} {D : ℝ} (hp : size p.val ≤ D) (hp' : size p.val⁻¹ ≤ D)
    (i j : Fin 7) : |p.val i j / p.val 0 0| ≤ D^2 := by
  rw [div_eq_mul_inv, abs_mul, inverse_leading, sq]
  exact mul_le_mul ((entry_le _ _ _).trans hp) ((entry_le _ _ _).trans hp')
    (abs_nonneg _) ((size_nonneg _).trans hp)

theorem ratio_le {p : P} {D : ℝ} (hp : size p.val ≤ D) (hp' : size p.val⁻¹ ≤ D) :
    ratio p ≤ D^2 :=
  (le_abs_self _).trans (leading_le hp hp' 1 1)

theorem shear_le {p : P} {D : ℝ} (hp : size p.val ≤ D) (hp' : size p.val⁻¹ ≤ D) :
    |shear p| ≤ D^2 := leading_le hp hp' 0 1


theorem chart_surjective (p : P) : ∃ x ∈ good, chart x = p := by
  obtain ⟨⟨t,n⟩,rfl⟩ := (na 7).surjective p
  obtain ⟨⟨a,r⟩,rfl⟩ := unpackT.symm.surjective t
  obtain ⟨⟨u,m⟩,rfl⟩ := unpackN.symm.surjective n
  refine ⟨((Real.exp a,u / Real.exp a),r,m), Real.exp_pos a, ?_⟩
  simp only [chart, Real.log_exp, mul_div_cancel₀ _ (Real.exp_pos a).ne']

theorem pivot_eq (x : Point) (hx : x ∈ good) (v : ℝ) :
    pivot (-v) (arrange x).1 x.1.1 = x.1.1 * (1 + shear (chart x)*v) := by
  rw [pivot, shear, chart_cross _ hx, chart_first _ hx]
  have hp : 0 < x.1.1 := hx
  field_simp
  ring

theorem shift_good (x : Point) (hx : x ∈ good) {v : ℝ} (h : |shear (chart x) * v| ≤ 1/2) :
    gaussShift (-v) x ∈ good := by
  change 0 < pivot (-v) (arrange x).1 x.1.1
  rw [pivot_eq _ hx]
  exact mul_pos hx (by linarith [(abs_le.mp h).1])

theorem phaseTime_chart (x : Point) (hx : x ∈ good) (v : ℝ) :
    -phaseTime (chart x) v = clock (-v) (arrange x).1 x.1.1 := by
  rw [phaseTime, ratio, chart_second x hx, chart_first x hx, clock, pivot_eq x hx]
  change -(Real.exp (x.2.1 0) / x.1.1 / x.1.1 * v / (1 + shear (chart x)*v)) =
    Real.exp (x.2.1 0) * (-v) / (x.1.1 * (x.1.1 * (1 + shear (chart x)*v)))
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem shift_formula (x : Point) (hx : x ∈ good) (v : ℝ)
    (hy : gaussShift (-v) x ∈ good) :
    X (phaseTime (chart x) v) * (chart (gaussShift (-v) x)).val = (chart x).val * X v := by
  have he := gaussShift_formula (-v) x hx hy
  have hinv (w : ℝ) : X (-w) = (X w)⁻¹ := (root_inv _ _).symm
  rw [← phaseTime_chart _ hx, hinv, hinv] at he
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq] at he
  exact he.symm


theorem phaseTime_abs (p : P) {v : ℝ} (h : |shear p * v| ≤ 1/2) :
    |phaseTime p v| ≤ 2 * ratio p * |v| := by
  have hd : 1/2 ≤ |1+shear p*v| :=
    le_trans (by linarith [(abs_le.mp h).1]) (le_abs_self _)
  rw [phaseTime, abs_div, abs_mul, abs_of_pos (ratio_pos p)]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)).mpr
  calc
    _ = 2 * ratio p * |v| * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by have := ratio_pos p; positivity)

theorem phaseTime_error (p : P) {v : ℝ} (h : |shear p * v| ≤ 1/2) :
    |phaseTime p v - ratio p * v| ≤ 2 * ratio p * |shear p| * |v|^2 := by
  have he : phaseTime p v - ratio p * v = -(phaseTime p v * (shear p*v)) := by
    have hp : 0 < 1+shear p*v := by linarith [(abs_le.mp h).1]
    have hh : phaseTime p v * (1+shear p*v) = ratio p * v :=
      div_mul_cancel₀ _ hp.ne'
    linarith only [hh]
  rw [he, abs_neg, abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right (phaseTime_abs p h)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

end KLP.Returns

