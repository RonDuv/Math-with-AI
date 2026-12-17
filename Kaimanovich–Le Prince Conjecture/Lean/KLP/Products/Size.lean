import KLP.Products.Coefficient

/-! Deterministic growth and cocycle identities on product sets. -/
open KLP.Haar KLP.Exterior
open scoped Pointwise
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

@[simp] theorem kappa_one : kappa 1 = 0 := by
  have hc : center 0 = 0 := by ext i; simp [center]
  simpa only [hc, a_zero, Subgroup.coe_one] using kappa_diag _ (center_descending (le_refl 0))

theorem tOut_mul (g h : G 7) (k : rotations 7) :
    tOut (g*h) k = tOut g k + tOut h (act g⁻¹ k) := by
  simp only [tOut, mul_inv_rev, sigma_mul, neg_add_rev]

theorem tOut_input (g : G 7) (k : rotations 7) : tOut g k = sigma g (act g⁻¹ k) := by
  simpa only [← act_mul, mul_inv_cancel, act_one] using tOut_act g (act g⁻¹ k)

theorem norm_sigma_le (g : G 7) (k : rotations 7) : ‖sigma g k‖ ≤ ‖kappa g‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  have hn := (sigma_le_kappa g⁻¹ (act g k) i).trans ((le_abs_self _).trans
    ((norm_le_pi_norm (kappa g⁻¹) i).trans_eq (gauge.inv_norm g)))
  rw [sigma_inverse, Pi.neg_apply] at hn
  exact ⟨neg_le.mp hn, (sigma_le_kappa g k i).trans ((le_abs_self _).trans
    (norm_le_pi_norm (kappa g) i))⟩

theorem norm_tOut_le (g : G 7) (k : rotations 7) : ‖tOut g k‖ ≤ ‖kappa g‖ := by
  rw [tOut_input]
  exact norm_sigma_le _ _

variable {Γ : Subgroup (G 7)} {R L : ℝ}

theorem norm_center_le (hR : 0 ≤ R) : ‖center R‖ ≤ 6*R := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  fin_cases i <;> norm_num [center, Real.norm_eq_abs, abs_of_nonneg hR] <;> linarith

namespace Walk

variable (w : Walk Γ R L)

theorem step_size {g : G 7} (hg : g ∈ w.S) : ‖kappa g‖ ≤ 7*R := by
  have h := norm_le_norm_sub_add (kappa g) (center R)
  linarith [w.shell _ hg, w.small, w.R_pos, norm_center_le w.R_pos.le]

theorem product_size {n : ℕ} {g : G 7} (hg : g ∈ w.products n) :
    ‖kappa g‖ ≤ 7*R*n := by
  induction n generalizing g with
  | zero =>
    have ho : g = 1 := by simpa using hg
    simp [ho, kappa_one]
  | succ n ih =>
    rw [products_succ] at hg
    obtain ⟨h,hh,s,hs,rfl⟩ := Finset.mem_mul.mp hg
    push_cast
    linarith [norm_le_norm_sub_add (kappa (h*s)) (kappa h),
      gauge.mul_right h s, ih hh, w.step_size hs]

end Walk
end KLP.Shell
