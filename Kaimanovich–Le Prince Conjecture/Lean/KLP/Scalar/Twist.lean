import KLP.Scalar.Angular
import KLP.Scalar.Variance

/-! The twisted primal and estimates in the Hölder and uniform norms. -/
open KLP.Haar KLP.Exterior KLP.Shell
noncomputable section
namespace KLP.Scalar

variable {Γ : Subgroup (G 7)} {R L C : ℝ} {w : Walk Γ R L}

def twisted (w : Walk Γ R L) (θ : Weight 7) (f : K → ℂ) (x : K) :=
  avg w (fun g => osc L θ x g * f (act g x))

theorem continuous_twisted (w : Walk Γ R L) (θ : Weight 7) {f : K → ℂ} (hf : Continuous f) :
    Continuous (twisted w θ f) := by
  unfold twisted avg
  apply continuous_finsetSum
  intro g _
  have hc := (continuous_tilt (phase L θ)).comp (continuous_cocycle g)
  exact continuous_const.smul (hc.mul (hf.comp (continuous_act g)))

private theorem norm_twist_sub (a b z t : ℂ) (ha : ‖a‖ = 1) :
    ‖a * z - b * t‖ ≤ ‖z-t‖ + ‖a-b‖ * ‖t‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (a*z) (a*t) (b*t)
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,ha,one_mul] at h
  exact h

theorem twisted_holder (h : Bounds w C) (θ : Weight 7)
    {f : K → ℂ} {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hf : Holder f A) (hb : ∀ x, ‖f x‖ ≤ M) :
    Holder (twisted w θ f) ((C * Real.exp (-R/16)) * A + 96*C * ‖θ‖/L * M) := by
  intro x y
  rw [twisted,twisted,← avg_sub]
  refine (norm_avg_le w _).trans ?_
  have ht (g : G 7) (_ : g ∈ w.S) :
      ‖osc L θ x g * f (act g x) - osc L θ y g * f (act g y)‖ ≤
        A * sep (act g x) (act g y) + (6 * ‖θ‖ * ‖sigma g x - sigma g y‖ / L) * M := by
    refine (norm_twist_sub _ _ _ _ (osc_norm _ _ _ _)).trans ?_
    exact add_le_add (hf _ _) (mul_le_mul (wave_lipschitz w.L_pos θ _ _) (hb _) (norm_nonneg _)
      (div_nonneg (by positivity) w.L_pos.le))
  refine (avg_mono w ht).trans ?_
  rw [avg_add,avg_mul,avg_mul_right,avg_div,avg_mul]
  have h₁ := mul_le_mul_of_nonneg_left (avg_sep h x y) ha
  have h₂ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (avg_sigma_diff h x y)
      (by positivity : 0 ≤ 6*‖θ‖)) w.L_pos.le) hm
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem centered_identity (w : Walk Γ R L) (a f : G 7 → ℂ) (z : ℂ) :
    avg w (fun g => a g * f g) = avg w a * avg w f +
      avg w (fun g => (a g - avg w a) * (f g - z)) := by
  have he (g : G 7) :
      (a g - avg w a) * (f g - z) =
        (a g * f g - avg w a * f g) - ((a g - avg w a) * z) := by ring
  simp only [he,avg_sub,avg_cmul_right,avg_cmul,avg_const,sub_self,zero_mul,sub_zero,
    add_sub_cancel]

theorem twisted_bound (h : Bounds w C) (hL : 1024*C ≤ L)
    (hl : 48*C/L ≤ patchMass C/64) (θ : Weight 7) (hθ : ‖θ‖ ≤ 1)
    {f : K → ℂ} {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hf : Holder f A) (hb : ∀ x, ‖f x‖ ≤ M) (x : K) :
    ‖twisted w θ f x‖ ≤ (1 - gap C * ‖θ‖^2) * M + 288 * ‖θ‖ * A := by
  let F (g : G 7) := f (act g x)
  let a := osc L θ x
  change ‖avg w (fun g => a g * F g)‖ ≤ _
  rw [centered_identity w a F (f 1)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((norm_avg_le w F).trans
      (avg_le w fun _ _ => hb _)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (mean_contraction h hL hl θ hθ x) hm)
  · refine (norm_avg_le w _).trans ?_
    have ht (g : G 7) (_ : g ∈ w.S) :
        ‖(a g - avg w a) * (F g - f 1)‖ ≤ ‖a g-avg w a‖ * (A * 12) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hf _ _).trans
        (mul_le_mul_of_nonneg_left (sep_le _ _) ha)) (norm_nonneg _)
    refine (avg_mono w ht).trans ?_
    rw [avg_mul_right]
    have hl' : 8*C ≤ L := by linarith [h.pos]
    exact (mul_le_mul_of_nonneg_right (osc_mean_distance h hl' θ x) (by positivity : 0 ≤ A*12)).trans_eq
      (by ring)

end KLP.Scalar
