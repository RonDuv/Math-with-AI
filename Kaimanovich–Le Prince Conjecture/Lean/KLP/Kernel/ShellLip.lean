import KLP.Kernel.Major
import KLP.Kernel.Walk
import KLP.Kernel.FlatLip

/-! Uniform variation of the normalized one-step profile on a bounded
neighborhood of a fixed increment. Both arguments are allowed to cross
the edge of the cutoff. -/

open KLP.Haar KLP.Shell KLP.Exterior
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

private theorem exp_diff_aux {x y B : ℝ} (hx : Real.exp x ≤ B) :
    Real.exp x - Real.exp y ≤ B * |x-y| := by
  have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, show x + (y-x) = y by ring] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (abs_nonneg (x-y)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (Real.exp_pos _).le)
  linarith

theorem exp_diff_le {x y B : ℝ} (hx : Real.exp x ≤ B) (hy : Real.exp y ≤ B) :
    |Real.exp x - Real.exp y| ≤ B * |x-y| := by
  rw [abs_sub_le_iff]
  exact ⟨exp_diff_aux hx, by rw [abs_sub_comm]; exact exp_diff_aux hy⟩

def bumpRate : ℝ := (Classical.choose lipschitz_bump).val

theorem bumpRate_nonneg : 0 ≤ bumpRate := (Classical.choose lipschitz_bump).property

theorem window_diff {L : ℝ} (hL : 1 ≤ L) (R : ℝ) (s t : Weight 7) :
    |window R L s - window R L t| ≤ bumpRate * ‖s-t‖ := by
  have h := (Classical.choose_spec lipschitz_bump).dist_le_mul
    (L⁻¹ • (s - center R)) (L⁻¹ • (t - center R))
  rw [Real.dist_eq, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hL))] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hL)) bumpRate_nonneg)

variable {Γ : Subgroup (G 7)} {R L A B : ℝ} {w : Walk Γ R L} {p : positive 7}

theorem shell_of_close {g : G 7} (hg : w.p g ≠ 0) (h : ‖kappa g - kappa p.val‖ ≤ B) :
    ‖kappa p.val - center R‖ ≤ L + B := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (kappa g) _).trans ?_
  rw [norm_sub_rev (kappa p.val), add_comm]
  exact add_le_add (w.ambient_shell hg).le h

def shellRate (A B : ℝ) : ℝ := A * Real.exp (12*B) * Real.exp ((1+B)/8)

theorem shellRate_nonneg (ha : 0 ≤ A) (B : ℝ) : 0 ≤ shellRate A B := by
  unfold shellRate
  positivity

private theorem exp_close {g : G 7} (h : ‖kappa g - kappa p.val‖ ≤ B) :
    Real.exp (-delta (kappa g)) ≤ Real.exp (12*B) * Real.exp (-delta (kappa p.val)) := by
  have hd := abs_sub_le_iff.mp (abs_delta_sub_le (kappa g) (kappa p.val))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

private theorem coef_bound (hw : Bounds w A) (hB : 0 ≤ B)
    (hp : ‖kappa p.val - center R‖ ≤ L + B) :
    (L^6)⁻¹ * (Real.exp (12*B) * Real.exp (-delta (kappa p.val))) / w.M ≤
      shellRate A B * damped R L p := by
  rw [div_eq_mul_inv]
  have ha := hw.pos
  have hm : w.M⁻¹ ≤ A := (inv_le_iff_one_le_mul₀ w.M_pos).mpr hw.lower
  calc
    _ ≤ (L^6)⁻¹ * (Real.exp (12*B) * Real.exp (-delta (kappa p.val))) * A :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = A * Real.exp (12*B) * ((L^6)⁻¹ * Real.exp (-delta (kappa p.val))) := by ring
    _ ≤ _ := by
      rw [shellRate, mul_assoc _ (Real.exp ((1+B)/8))]
      exact mul_le_mul_of_nonneg_left (profile_damped hB w.large hp) (by positivity)

theorem walk_bound (hw : Bounds w A) (hB : 0 ≤ B)
    {g : G 7} (h : ‖kappa g - kappa p.val‖ ≤ B) :
    w.p g ≤ shellRate A B * damped R L p := by
  by_cases he : w.p g = 0
  · rw [he]
    exact mul_nonneg (shellRate_nonneg hw.pos.le _) (damped_nonneg _ _ _)
  refine le_trans ?_ (coef_bound hw hB (shell_of_close he h))
  exact div_le_div_of_nonneg_right ((ψ_le _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (exp_close h) (by positivity))) w.M_pos.le

theorem walk_diff (hw : Bounds w A) (hB : 0 ≤ B)
    {g g' : G 7} (h : ‖kappa g - kappa p.val‖ ≤ B)
    (h' : ‖kappa g' - kappa p.val‖ ≤ B) :
    |w.p g - w.p g'| ≤ (12 + bumpRate) * shellRate A B * damped R L p *
      ‖kappa g - kappa g'‖ := by
  have ha := hw.pos
  have hb := bumpRate_nonneg
  have hd := damped_nonneg R L p
  have hv := shellRate_nonneg ha.le B
  by_cases he : w.p g = 0 ∧ w.p g' = 0
  · rw [he.1, he.2, sub_self, abs_zero]
    positivity
  have hp : ‖kappa p.val - center R‖ ≤ L + B := by
    by_cases hn : w.p g = 0
    · exact shell_of_close (fun hg => he ⟨hn,hg⟩) h'
    exact shell_of_close hn h
  let P := Real.exp (12*B) * Real.exp (-delta (kappa p.val))
  have hP : 0 ≤ P := by unfold P; positivity
  let d := ‖kappa g - kappa g'‖
  have hd' : 0 ≤ d := norm_nonneg _
  have hexp : |Real.exp (-delta (kappa g)) - Real.exp (-delta (kappa g'))| ≤ P * (12*d) := by
    refine (exp_diff_le (exp_close h) (exp_close h')).trans (mul_le_mul_of_nonneg_left ?_ hP)
    rw [neg_sub_neg, abs_sub_comm]
    exact abs_delta_sub_le _ _
  have hwin : |window R L (kappa g)| ≤ 1 := by
    rw [window, abs_of_nonneg (bump_nonneg _)]
    exact bump_le_one _
  have hmul := mul_diff_norm (Real.exp (-delta (kappa g))) (window R L (kappa g))
    (Real.exp (-delta (kappa g'))) (window R L (kappa g'))
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hmul
  have hsub := hmul.trans (add_le_add
    (mul_le_mul hexp hwin (abs_nonneg _) (by positivity))
    (mul_le_mul (exp_close h') (window_diff w.large R _ _) (abs_nonneg _) hP))
  rw [Walk.p, Walk.p, ← sub_div, abs_div, abs_of_pos w.M_pos, ψ, ψ, mul_assoc, mul_assoc,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (L^6)⁻¹)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub
    (by positivity : 0 ≤ (L^6)⁻¹)) w.M_pos.le).trans ?_
  calc
    _ = (12 + bumpRate) * ((L^6)⁻¹ * P / w.M) * d := by dsimp [d,P]; ring
    _ ≤ (12 + bumpRate) * (shellRate A B * damped R L p) * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (coef_bound hw hB hp) (by positivity)) hd'
    _ = _ := by rw [← mul_assoc]

end KLP.Kernel
