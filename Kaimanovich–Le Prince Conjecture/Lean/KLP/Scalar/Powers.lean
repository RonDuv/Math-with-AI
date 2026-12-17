import KLP.Scalar.Twist

/-! Simultaneous uniform and Hölder estimates for all powers. -/
open KLP.Haar KLP.Exterior KLP.Shell Filter
noncomputable section
namespace KLP.Scalar

variable {Γ : Subgroup (G 7)} {R L C : ℝ} {w : Walk Γ R L}

structure Prepared (w : Walk Γ R L) (C : ℝ) : Prop where
  estimates : Bounds w C
  width : 1024*C ≤ L
  concentrated : 48*C/L ≤ patchMass C/64
  angular : C * Real.exp (-R/16) ≤ 1/4
  feedback : 288*(192*C)/L ≤ gap C/2

theorem eventually_prepared {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, ∀ {Γ : Subgroup (G 7)} (w : Walk Γ R (c*R)), Bounds w C → Prepared w C := by
  have hL : Tendsto (fun R : ℝ => c*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have hg := gap_pos hC
  have hm := patchMass_pos hC
  filter_upwards [eventually_ge_atTop (64*C),hL.eventually (eventually_ge_atTop (1024*C)),
    hL.eventually (eventually_ge_atTop (48*C/(patchMass C/64))),
    hL.eventually (eventually_ge_atTop (288*(192*C)/(gap C/2)))] with R hr h₁ h₂ h₃
  intro Γ w hw
  refine ⟨hw,h₁,?_,?_,?_⟩
  · rw [div_le_iff₀ w.L_pos,mul_comm _ (c*R)]
    exact (div_le_iff₀ (by positivity : 0 < patchMass C/64)).mp h₂
  · rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (R/16)]
  · rw [div_le_iff₀ w.L_pos,mul_comm _ (c*R)]
    exact (div_le_iff₀ (by positivity : 0 < gap C/2)).mp h₃

def rate (C : ℝ) (θ : Weight 7) := Real.exp (-(gap C/2) * ‖θ‖^2)

theorem rate_pos (C : ℝ) (θ : Weight 7) : 0 < rate C θ := Real.exp_pos _

theorem rate_linear (C : ℝ) (θ : Weight 7) :
    1-gap C/2 * ‖θ‖^2 ≤ rate C θ := by
  unfold rate
  linarith [Real.add_one_le_exp (-(gap C/2) * ‖θ‖^2)]

theorem rate_lower (C : ℝ) {θ : Weight 7} (hθ : ‖θ‖ ≤ 1) : 3/4 ≤ rate C θ := by
  refine le_trans ?_ (rate_linear C θ)
  have hg := mul_le_mul_of_nonneg_right (gap_small C) (sq_nonneg ‖θ‖)
  nlinarith [norm_nonneg θ]

def slope (C L : ℝ) (θ : Weight 7) := 192*C * ‖θ‖ / L

theorem Prepared.slope_nonneg (h : Prepared w C) (θ : Weight 7) : 0 ≤ slope C L θ :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.estimates.pos.le) (norm_nonneg _)) w.L_pos.le

theorem Prepared.bound_step (h : Prepared w C) (θ : Weight 7) (n : ℕ) :
    (1-gap C * ‖θ‖^2) * rate C θ ^ n + 288 * ‖θ‖ * (slope C L θ * rate C θ ^ n) ≤
      rate C θ ^ (n+1) := by
  have hm := pow_nonneg (rate_pos C θ).le n
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.feedback
    (sq_nonneg ‖θ‖)) hm
  rw [pow_succ' (rate C θ) n]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rate_linear C θ) hm)
  unfold slope
  calc
    _ = (1-gap C * ‖θ‖^2) * rate C θ ^ n +
        (288 * (192*C) / L * ‖θ‖^2 * rate C θ ^ n) := by ring
    _ ≤ _ := (add_le_add le_rfl hl).trans_eq (by ring)

theorem Prepared.holder_step (h : Prepared w C) {θ : Weight 7} (hθ : ‖θ‖ ≤ 1) (n : ℕ) :
    C * Real.exp (-R/16) * (slope C L θ * rate C θ ^ n) +
      96*C * ‖θ‖/L * rate C θ ^ n ≤ slope C L θ * rate C θ ^ (n+1) := by
  have hp := mul_nonneg (h.slope_nonneg θ) (pow_nonneg (rate_pos C θ).le n)
  have hl := mul_le_mul_of_nonneg_right h.angular hp
  have hr := mul_le_mul_of_nonneg_right (rate_lower C hθ) hp
  rw [pow_succ' (rate C θ) n]
  refine le_trans ?_ (hr.trans_eq (by ring))
  refine (add_le_add hl le_rfl).trans_eq ?_
  unfold slope
  ring

theorem twisted_powers (h : Prepared w C) {θ : Weight 7} (hθ : ‖θ‖ ≤ 1) (n : ℕ) :
    (∀ x, ‖(twisted w θ)^[n] (fun _ => 1) x‖ ≤ rate C θ ^ n) ∧
      Holder ((twisted w θ)^[n] (fun _ => 1)) (slope C L θ * rate C θ ^ n) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,norm_one,le_refl,implies_true,true_and,mul_one]
    intro x y
    rw [sub_self,norm_zero]
    exact mul_nonneg (h.slope_nonneg θ) (sep_nonneg _ _)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hm := pow_nonneg (rate_pos C θ).le n
    have ha := mul_nonneg (h.slope_nonneg θ) hm
    exact ⟨fun x =>
      (twisted_bound h.estimates h.width h.concentrated θ hθ ha hm ih.2 ih.1 x).trans
        (h.bound_step θ n),
      fun x y => (twisted_holder h.estimates θ ha hm ih.2 ih.1 x y).trans
        (mul_le_mul_of_nonneg_right (h.holder_step hθ n) (sep_nonneg _ _))⟩

theorem twisted_decay (h : Prepared w C) {θ : Weight 7} (hθ : ‖θ‖ ≤ 1) (n : ℕ) (x : K) :
    ‖(twisted w θ)^[n] (fun _ => 1) x‖ ≤ Real.exp (-(gap C/2) * n * ‖θ‖^2) := by
  refine ((twisted_powers h hθ n).1 x).trans_eq ?_
  rw [rate,← Real.exp_nat_mul]
  congr 1
  ring

end KLP.Scalar
