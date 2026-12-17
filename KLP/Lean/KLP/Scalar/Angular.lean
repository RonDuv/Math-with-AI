import KLP.Scalar.Average

/-! Explicit angular contraction for the real primal and its tilted version. -/
open KLP.Haar KLP.Exterior KLP.Shell
noncomputable section
namespace KLP.Scalar

variable {Γ : Subgroup (G 7)} {R L C : ℝ} {w : Walk Γ R L}

def sep (x y : K) := flagDist x y ^ (1/8:ℝ)

theorem sep_nonneg (x y : K) : 0 ≤ sep x y :=
  Real.rpow_nonneg (flagDist_nonneg _ _) _

theorem sep_le (x y : K) : sep x y ≤ 12 := by
  refine (Real.rpow_le_rpow (flagDist_nonneg x y) (flagDist_le x y) (by norm_num : (0:ℝ) ≤ 1/8)).trans ?_
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 12) (by norm_num : (1/8:ℝ) ≤ 1)

def primal (w : Walk Γ R L) (f : K → ℝ) (x : K) :=
  ∑ g ∈ w.S, w.p g * f (act g x)

def Holder {F : Type} [NormedAddCommGroup F] (f : K → F) (A : ℝ) : Prop :=
  ∀ x y, ‖f x - f y‖ ≤ A * sep x y

theorem avg_sep (h : Bounds w C) (x y : K) :
    avg w (fun g => sep (act g x) (act g y)) ≤
      (C * Real.exp (-R/16)) * sep x y := by
  have ht (g : G 7) (hg : g ∈ w.S) :
      sep (act g x) (act g y) ≤
      Real.exp (-R/16) * ((Real.exp (dIn g x/8) + Real.exp (dIn g y/8))/2) * sep x y := by
    have ha := act_dist_holder g (w.regular g hg) x y (by norm_num : (0:ℝ) ≤ 1/8)
    rw [delta_sub,delta_sub,show -(R/2)*(1/8) = -R/16 by ring,show
      (delta (kappa g) - delta (sigma g x))*(1/8) = dIn g x/8 by rw [dIn]; ring,show
      (delta (kappa g) - delta (sigma g y))*(1/8) = dIn g y/8 by rw [dIn]; ring] at ha
    exact ha
  refine (avg_mono w ht).trans ?_
  rw [avg_mul_right,avg_mul,avg_div,avg_add,mul_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [defect_moment h x,defect_moment h y]) (Real.exp_pos _).le) (sep_nonneg _ _)

theorem avg_sigma_diff (h : Bounds w C) (x y : K) :
    avg w (fun g => ‖sigma g x - sigma g y‖) ≤ 16*C * sep x y := by
  have ht (g : G 7) (_ : g ∈ w.S) :
      ‖sigma g x - sigma g y‖ ≤
        sep x y * (Real.exp (dIn g x/8) + Real.exp (dIn g y/8)) / (1/8) := by
    have ha := sigma_norm_holder g x y (by norm_num : (0:ℝ) < 1/8) (by norm_num)
    rw [delta_sub,delta_sub] at ha
    refine ha.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sep_nonneg x y)) (by norm_num))
    exact add_le_add (Real.exp_le_exp.mpr (by change dIn g x/2 * (1/8) ≤ _; linarith [dIn_nonneg g x]))
      (Real.exp_le_exp.mpr (by change dIn g y/2 * (1/8) ≤ _; linarith [dIn_nonneg g y]))
  refine (avg_mono w ht).trans ?_
  rw [avg_div,avg_mul,avg_add]
  have hu := mul_le_mul_of_nonneg_left (add_le_add (defect_moment h x) (defect_moment h y))
    (sep_nonneg x y)
  linarith

theorem primal_holder (h : Bounds w C) {A : ℝ} (ha : 0 ≤ A) {f : K → ℝ} (hf : Holder f A) :
    Holder (primal w f) ((C * Real.exp (-R/16)) * A) := by
  intro x y
  rw [primal,primal,Real.norm_eq_abs,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ avg w (fun g => A * sep (act g x) (act g y)) := by
      rw [avg_real]
      refine Finset.sum_le_sum fun g _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (w.p_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hf _ _) (w.p_nonneg g)
    _ ≤ _ := by
      rw [avg_mul,mul_comm (C*_),mul_assoc]
      exact mul_le_mul_of_nonneg_left (avg_sep h x y) ha

theorem primal_holder_iterate (h : Bounds w C) {A : ℝ} (ha : 0 ≤ A)
    {f : K → ℝ} (hf : Holder f A) (n : ℕ) :
    Holder ((primal w)^[n] f) ((C * Real.exp (-R/16)) ^ n * A) := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply,pow_zero,one_mul] using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact primal_holder h (by have := h.pos; positivity) ih

theorem primal_holder_exp (h : Bounds w C) (hc : C ≤ Real.exp (R/32))
    {A : ℝ} (ha : 0 ≤ A) {f : K → ℝ} (hf : Holder f A) (n : ℕ) :
    Holder ((primal w)^[n] f) (Real.exp (-R*n/32) * A) := by
  intro x y
  refine (primal_holder_iterate h ha hf n x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha) (sep_nonneg _ _))
  have he : C * Real.exp (-R/16) ≤ Real.exp (-R/32) := by
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos (-R/16)).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show -R*n/32 = (n:ℝ)*(-R/32) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (mul_nonneg h.pos.le (Real.exp_pos _).le) he _

end KLP.Scalar
