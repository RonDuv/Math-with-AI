import KLP.Scalar.Phase

/-! Finite averages for a shell walk and an elementary variance identity. -/
open KLP.Haar KLP.Exterior KLP.Shell
open scoped RealInnerProductSpace
noncomputable section
namespace KLP.Scalar

variable {Γ : Subgroup (G 7)} {R L C : ℝ}
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def avg (w : Walk Γ R L) (f : G 7 → E) : E := ∑ g ∈ w.S, w.p g • f g

theorem avg_real (w : Walk Γ R L) (f : G 7 → ℝ) :
    avg w f = ∑ g ∈ w.S, w.p g * f g := rfl

theorem avg_complex (w : Walk Γ R L) (f : G 7 → ℂ) :
    avg w f = ∑ g ∈ w.S, (w.p g : ℂ) * f g := by simp only [avg,Complex.real_smul]

@[simp] theorem avg_const (w : Walk Γ R L) (x : E) :
    avg w (fun _ => x) = x := by rw [avg,← Finset.sum_smul,w.p_sum,one_smul]

theorem avg_add (w : Walk Γ R L) (f h : G 7 → E) :
    avg w (fun g => f g + h g) = avg w f + avg w h := by
  simp only [avg,smul_add,Finset.sum_add_distrib]

theorem avg_sub (w : Walk Γ R L) (f h : G 7 → E) :
    avg w (fun g => f g - h g) = avg w f - avg w h := by
  simp only [avg,smul_sub,Finset.sum_sub_distrib]

theorem avg_mul (w : Walk Γ R L) (a : ℝ) (f : G 7 → ℝ) :
    avg w (fun g => a * f g) = a * avg w f := by
  rw [avg_real,avg_real,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_mul_right (w : Walk Γ R L) (f : G 7 → ℝ) (a : ℝ) :
    avg w (fun g => f g * a) = avg w f * a := by
  simp only [avg_real,Finset.sum_mul,mul_assoc]

theorem avg_cmul (w : Walk Γ R L) (a : ℂ) (f : G 7 → ℂ) :
    avg w (fun g => a * f g) = a * avg w f := by
  rw [avg_complex,avg_complex,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_cmul_right (w : Walk Γ R L) (f : G 7 → ℂ) (a : ℂ) :
    avg w (fun g => f g * a) = avg w f * a := by
  simp only [avg_complex,Finset.sum_mul,mul_assoc]

theorem avg_div (w : Walk Γ R L) (f : G 7 → ℝ) (a : ℝ) :
    avg w (fun g => f g / a) = avg w f / a := by
  simp only [div_eq_mul_inv,avg_mul_right]

theorem avg_congr (w : Walk Γ R L) {f h : G 7 → E}
    (hf : ∀ g ∈ w.S, f g = h g) : avg w f = avg w h :=
  Finset.sum_congr rfl fun g hg => congrArg (w.p g • ·) (hf g hg)

theorem avg_mono (w : Walk Γ R L) {f h : G 7 → ℝ}
    (hf : ∀ g ∈ w.S, f g ≤ h g) : avg w f ≤ avg w h :=
  Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hf g hg) (w.p_nonneg g)

theorem avg_le (w : Walk Γ R L) {f : G 7 → ℝ} {a : ℝ}
    (hf : ∀ g ∈ w.S, f g ≤ a) : avg w f ≤ a :=
  (avg_mono w (h := fun _ => a) hf).trans_eq (avg_const w a)

theorem avg_nonneg (w : Walk Γ R L) {f : G 7 → ℝ}
    (hf : ∀ g ∈ w.S, 0 ≤ f g) : 0 ≤ avg w f :=
  Finset.sum_nonneg fun g hg => mul_nonneg (w.p_nonneg g) (hf g hg)

theorem norm_avg_le (w : Walk Γ R L) (f : G 7 → ℂ) :
    ‖avg w f‖ ≤ avg w (fun g => ‖f g‖) := by
  rw [avg]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun g _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.p_nonneg _)]
  rfl

theorem avg_norm_sub_le (w : Walk Γ R L) (f : G 7 → ℂ) (z : ℂ) :
    avg w (fun g => ‖f g - avg w f‖) ≤ 2 * avg w (fun g => ‖f g - z‖) := by
  have h := norm_avg_le w (fun g => f g - z)
  rw [avg_sub,avg_const,norm_sub_rev] at h
  refine (avg_mono w (fun g _ => norm_sub_le_norm_sub_add_norm_sub (f g) z (avg w f))).trans ?_
  rw [avg_add,avg_const,two_mul]
  exact add_le_add le_rfl h

theorem avg_sq_le (w : Walk Γ R L) (f : G 7 → ℝ) :
    (avg w f)^2 ≤ avg w (fun g => (f g)^2) := by
  have h := avg_mono w (f := fun g => 2 * avg w f * f g - (avg w f)^2)
    (h := fun g => (f g)^2) (fun g _ => by nlinarith [sq_nonneg (f g - avg w f)])
  rw [avg_sub,avg_mul,avg_const] at h
  linarith

theorem avg_unit_variance (w : Walk Γ R L) (f : G 7 → ℂ) (hf : ∀ g, ‖f g‖ = 1) :
    (avg w (fun g => ‖f g - avg w f‖))^2 ≤ 1 - ‖avg w f‖ ^ 2 := by
  let z := avg w f
  have hi : avg w (fun g => ⟪f g,z⟫) = ‖z‖ ^ 2 := by
    calc
      _ = ⟪avg w f,z⟫ := by simp only [avg, sum_inner, real_inner_smul_left, smul_eq_mul]
      _ = _ := real_inner_self_eq_norm_sq z
  refine (avg_sq_le w (fun g => ‖f g - z‖)).trans_eq ?_
  simp only [norm_sub_sq_real,hf,one_pow]
  rw [avg_add,avg_sub,avg_const,avg_mul,hi,avg_const]
  dsimp only [z]
  ring

theorem defect_moment {w : Walk Γ R L} (h : Bounds w C) (x : K) :
    avg w (fun g => Real.exp (dIn g x / 8)) ≤ C := h.moment x

theorem mean_defect {w : Walk Γ R L} (h : Bounds w C) (x : K) :
    avg w (fun g => dIn g x) ≤ 8*C := by
  have hm := avg_mono w (f := fun g => dIn g x) (h := fun g => 8 * Real.exp (dIn g x / 8))
    (fun g _ => by linarith [Real.add_one_le_exp (dIn g x / 8)])
  rw [avg_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (defect_moment h x) (by norm_num))

end KLP.Scalar
