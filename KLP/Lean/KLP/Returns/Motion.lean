import KLP.Returns.Ratio
import Mathlib.Tactic.Group

/-! Bounds on the triangular factor left after conjugation. -/
noncomputable section
open KLP.Haar KLP.Kernel KLP.Spectral KLP.Shell
open scoped KLP.Haar.Borel

namespace KLP.Returns

theorem inc_X (s : ℝ) : inc (X s) = |s| := inc_root _ _

theorem X_inverse (s : ℝ) : (X s)⁻¹ = X (-s) := root_inv _ _

theorem X_size {s : ℝ} (hs : |s| ≤ 1) : size (X s) ≤ 2 :=
  size_le_two ((inc_X s).trans_le hs)

theorem inc_X_mul {s : ℝ} (hs : |s| ≤ 1) (g : G 7) :
    inc (X s * g) ≤ 14 * inc g + |s| := by
  refine (inc_mul _ _).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (inc_nonneg _))
    (inc_X _).le)
  linarith [X_size hs]

theorem inc_mul_X {s : ℝ} (hs : |s| ≤ 1) (g : G 7) :
    inc (g * X s) ≤ 14 * inc g + |s| := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flat (X s)) _).trans
    (add_le_add ((left_move _ _).trans ?_) (inc_X _).le)
  exact (mul_le_mul_of_nonneg_left (X_size hs)
    (mul_nonneg (by norm_num) (inc_nonneg _))).trans_eq (by ring)

variable {p q : P} {s v D : ℝ}

theorem residual_right (he : X s * q.val = p.val * X v) :
    q.val⁻¹ * p.val = X (-v) * (p.val⁻¹ * X s * p.val) := by
  rw [← X_inverse]
  have hq := eq_inv_mul_iff_mul_eq.mpr he
  rw [hq]
  group

theorem residual_left (he : X s * q.val = p.val * X v) :
    p.val⁻¹ * q.val = p.val⁻¹ * X (-s) * p.val * X v := by
  rw [← X_inverse, eq_inv_mul_iff_mul_eq.mpr he]
  group

theorem reverse_motion (he : X s * q.val = p.val * X v) :
    X (-s) * p.val = q.val * X (-v) := by
  rw [← X_inverse, ← X_inverse]
  rw [eq_mul_inv_iff_mul_eq]
  rw [mul_assoc, ← he, inv_mul_cancel_left]


theorem residual_right_bounded (he : X s * q.val = p.val * X v) (hv : |v| ≤ 1)
    (hp : size p.val ≤ D) (hp' : size p.val⁻¹ ≤ D) (hD : 1 ≤ D)
    (hs : |s| ≤ 2 * D^2 * |v|) :
    inc (q.val⁻¹ * p.val) ≤ 1400 * D^4 * |v| := by
  rw [residual_right he]
  have hD0 := zero_le_one.trans hD
  have h1 := inc_X_mul ((abs_neg v).trans_le hv) (p.val⁻¹ * X s * p.val)
  rw [abs_neg] at h1
  have h2 : inc (p.val⁻¹ * X s * p.val) ≤ 49 * D * D * (2*D^2*|v|) := by
    have ht := inc_conj p.val (X s)
    rw [inc_X] at ht
    exact ht.trans (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left hp' (by norm_num)) hp (size_nonneg _) (by positivity))
        hs (abs_nonneg _) (by positivity))
  have h3 : |v| ≤ D^4 * |v| :=
    le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hD)
  linarith only [h1,h2,h3,abs_nonneg v]

theorem exists_residual (p : P) (v : ℝ) (hp : size p.val ≤ D)
    (hp' : size p.val⁻¹ ≤ D) (hD : 1 ≤ D) (hv : D^2 * |v| ≤ 1/2) :
    ∃ (s : ℝ) (u : P), X s * p.val = p.val * X v * u.val ∧
      |s| ≤ 2 * D^2 * |v| ∧ inc u.val ≤ 1400 * D^4 * |v| := by
  have ha : |shear p * v| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (shear_le hp hp') (abs_nonneg _)).trans hv
  have ht : |phaseTime p v| ≤ 2 * D^2 * |v| :=
    (phaseTime_abs p ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ratio_le hp hp') (by norm_num)) (abs_nonneg _))
  have hv' : |v| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hD)).trans
      (hv.trans (by norm_num))
  obtain ⟨x,hx,rfl⟩ := chart_surjective p
  let q := chart (gaussShift (-v) x)
  have he := shift_formula x hx v (shift_good x hx ha)
  refine ⟨phaseTime (chart x) v,q⁻¹ * chart x,?_,ht,
    residual_right_bounded he hv' hp hp' hD ht⟩
  rw [← he, Subgroup.coe_mul, Subgroup.coe_inv]
  change _ = X _ * q.val * (q.val⁻¹ * (chart x).val)
  group

