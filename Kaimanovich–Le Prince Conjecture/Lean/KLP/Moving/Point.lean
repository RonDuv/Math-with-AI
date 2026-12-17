import KLP.Moving.Shift

/-! Comparison before integration. In the high test the approximating
endpoint is simply the old point. In the low test it retains one root. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling KLP.Spectral
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {i : Fin 7} (hi : i ≠ 0) {b ρ Q r s : ℝ} {g x : G 7} {p : P}

def model (high : Bool) (g x : G 7) (p : P) (Q s : ℝ) : G 7 :=
  if high then endPoint g x p else endPoint g x p * mainMove hi g x p Q s

def loss (N : ℕ) (s : ℝ) : ℝ := 1 + |s|^N

theorem loss_one (N : ℕ) (s : ℝ) : 1 ≤ loss N s :=
  le_add_of_nonneg_right (by positivity)

theorem loss_pos (N : ℕ) (s : ℝ) : 0 < loss N s :=
  zero_lt_one.trans_le (loss_one N s)

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {A : Cutoffs Γ} {V : Buffer A} {R L : ℝ} {w : Walk Γ R L}
    {B : Cell} {m : C(K, ℝ)} {t H C β : ℝ} {F : C(Z Γ,ℂ)} {high : Bool} {N : ℕ}

theorem Terminal.model_small (hF : Terminal F t β C H)
    (hv : Valid i g x p b ρ Q) (hb : Large b)
    (hρ : 0 ≤ ρ) (hs : |s| ≤ Real.exp b)
    (hg : high = true → height (tOut g (kPart x)) 0 - height (tOut g (kPart x)) i +
      200*b + ρ ≤ Q) :
    ‖F (invProj Γ (endPoint g (x * stepRoot hi Q s) p)) -
        F (invProj Γ (model hi high g x p Q s))‖ ≤ Real.exp (C*t-ρ) * H := by
  let Y := model hi high g x p Q s
  let Z := endPoint g (x * stepRoot hi Q s) p
  have h : inc (Y⁻¹ * Z) ≤ Real.exp (-ρ) := by
    dsimp only [Y, Z, model]
    rw [end_shift]
    split
    · rw [inv_mul_cancel_left]
      exact hv.exact_extra hi hb hρ hs (hg ‹_›)
    · rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      exact hv.main_error hi hb hρ hs
  have he := (hF.lip (invProj Γ Y) (Y⁻¹ * Z)).trans
    (mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_pos _).le hF.nonneg))
  rw [← invProj_mul, mul_inv_cancel_left,mul_right_comm,← Real.exp_add, ← sub_eq_add_neg] at he
  exact he


theorem loss_tail (h : Real.exp b ≤ |s|) (e : ℝ)
    (hN : e + b ≤ N*b) : Real.exp e ≤ Real.exp (-b) * loss N s := by
  have he := Real.exp_le_exp.mpr hN
  rw [Real.exp_add,Real.exp_nat_mul] at he
  rw [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _),mul_comm]
  exact he.trans ((pow_le_pow_left₀ (Real.exp_pos _).le h N).trans (le_add_of_nonneg_left zero_le_one))

namespace Ready
variable (h : Ready w i B g m r b ρ Q) (hf : Fixed V b)
include h hf

theorem amp_le (x : G 7) (p : P) : ‖amp A g m x p‖ ≤ Real.exp (2*b) * env V R r B g x p := by
  by_cases ha : amp A g m x p = 0
  · rw [ha,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le env_nonneg
  have hz := h.zone V ha
  have hx := V.mem_U hz.src
  have hy : endPoint g x p ∈ tsupport V.ξ.val :=
    subset_tsupport _ (ne_of_gt (zero_lt_one.trans_le hz.tgt))
  have hs := (hf.src _ hx _ hx).val
  have ht := (hf.tgt _ hy _ hy).val
  rw [mul_one] at hs ht
  rw [amp,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le hz.one)
  rw [two_mul,Real.exp_add]
  exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (h.abs _)).trans hs) ht
    (norm_nonneg _) (Real.exp_pos _).le


variable (hR : 1 ≤ R) (hR' : 7*R ≤ b) (hρ : 0 ≤ ρ)
  (hF : Terminal F t β C H)
  (hg : high = true → ∀ k, m k ≠ 0 →
    height (tOut g k) 0 - height (tOut g k) i + 200*b + ρ ≤ Q)
  (hC : C*t + 10*b ≤ ρ)
  (hN : C*t + 4*b ≤ N*b)

include hρ hF hg hC in
theorem small_model (hs : |s| ≤ Real.exp b) (x : G 7) (p : P) :
    ‖amp A g m x p‖ *
    ‖F (invProj Γ (endPoint g (x*stepRoot hi Q s) p)) -
      F (invProj Γ (model hi high g x p Q s))‖ ≤
    Real.exp (-b) * (H * env V R r B g x p) := by
  by_cases ha : amp A g m x p = 0
  · rw [ha,norm_zero,zero_mul]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hF.nonneg env_nonneg)
  have hv := h.valid hf ha
  have he := hF.model_small hi hv hf.toLarge hρ hs (fun ht => hg ht _ (amp_active ha).2.1)
  have hp := hf.toLarge.pos
  have hm := mul_le_mul (h.amp_le hf x p) he (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le env_nonneg)
  refine hm.trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add,mul_comm (env _ _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (mul_nonneg hF.nonneg env_nonneg)

def item (A : Cutoffs Γ) (F : C(Z Γ,ℂ)) (g x : G 7) (p : P) (m : C(K, ℝ)) (y : G 7) : ℂ :=
  amp A g m x p * F (invProj Γ y)


def price (V : Buffer A) (R r : ℝ) (B : Cell) (f : Z Γ → ℝ)
    (g x : G 7) (p : P) : ℝ :=
  env V R r B g x p * f (invProj Γ (endPoint g x p))

include hR hR' hρ hF hg hC hN in
theorem point (ht : 0 ≤ C*t) (s : ℝ) (x : G 7) (p : P) :
    ‖item A F g (x*stepRoot hi Q s) p m (endPoint g (x*stepRoot hi Q s) p) -
      item A F g x p m (model hi high g x p Q s)‖ ≤
    Real.exp (-b) * loss N s *
      (price V R r B (fun z => ‖F z‖) g (x*stepRoot hi Q s) p +
        H * price V R r B (fun _ => 1) g x p) := by
  have hb := hf.toLarge.pos
  have hH := hF.nonneg
  have hp := loss_pos N s
  simp only [item,price,mul_one]
  rw [mul_add]
  rcases le_total |s| (Real.exp b) with hs | hs
  · refine (mul_diff_norm _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((h.amp_diff hi hf hR hR' hρ hs x p).trans ?_)
        (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (show -100*b ≤ -b by linarith)).trans
        (le_mul_of_one_le_right (Real.exp_pos _).le (loss_one _ _))) env_nonneg
    · exact (h.small_model hi hf hρ hF hg hC hs x p).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos _).le (loss_one _ _))
          (mul_nonneg hH env_nonneg))

  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((h.amp_le hf _ _).trans
        (mul_le_mul_of_nonneg_right (loss_tail hs _ (by linarith)) env_nonneg)) (norm_nonneg _)
    · refine (mul_le_mul (h.amp_le hf x p) ((F.norm_coe_le_norm _).trans hF.sup)
        (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le env_nonneg)).trans ?_
      rw [mul_mul_mul_comm,← Real.exp_add,mul_comm (env _ _ _ _ _ _ _)]
      exact mul_le_mul_of_nonneg_right (loss_tail hs _ (by linarith)) (mul_nonneg hH env_nonneg)

end Ready
end KLP.Moving
