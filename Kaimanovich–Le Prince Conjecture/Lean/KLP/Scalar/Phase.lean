import KLP.Haar.Tilt
import KLP.Exterior.Holder
import KLP.Shell.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Real frequency parameters in the six fundamental weight coordinates. -/
open KLP.Haar KLP.Exterior KLP.Shell
noncomputable section
namespace KLP.Scalar

def phase (L : ℝ) (θ : Weight 7) : Weight 7 →ₗ[ℝ] ℂ where
  toFun t := Complex.I * (((∑ i, θ i * t i) / L : ℝ) : ℂ)
  map_add' x y := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div,Complex.ofReal_add]
  map_smul' a x := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
    rw [show (∑ i, θ i * (a * x i)) = a * ∑ i, θ i * x i from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _]
    rw [mul_div_assoc,Complex.ofReal_mul,mul_left_comm]

theorem phase_apply (L : ℝ) (θ t : Weight 7) :
    phase L θ t = Complex.I * (((∑ i, θ i * t i)/L : ℝ) : ℂ) := rfl

@[simp] theorem phase_zero (L : ℝ) : phase L 0 = 0 := by
  apply LinearMap.ext
  intro t
  rw [phase_apply]
  simp

def wave (L : ℝ) (θ t : Weight 7) : ℂ := Complex.exp (phase L θ t)

theorem wave_weight (L : ℝ) (θ : Weight 7) (p : positive 7) :
    wave L θ (weight p) = tilt (phase L θ) p := rfl

@[simp] theorem wave_norm (L : ℝ) (θ t : Weight 7) : ‖wave L θ t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

@[simp] theorem wave_zero (L : ℝ) (t : Weight 7) : wave L 0 t = 1 := by simp [wave]

theorem wave_add (L : ℝ) (θ s t : Weight 7) :
    wave L θ (s+t) = wave L θ s * wave L θ t := by
  rw [wave,map_add,Complex.exp_add]
  rfl

theorem wave_sub_norm (L : ℝ) (θ s t : Weight 7) :
    ‖wave L θ s - wave L θ t‖ = ‖wave L θ (s-t) - 1‖ := by
  have he : wave L θ s = wave L θ (s-t) * wave L θ t := by rw [← wave_add,sub_add_cancel]
  rw [he,← sub_one_mul, norm_mul,wave_norm,mul_one]

theorem phase_norm_le {L : ℝ} (hL : 0 < L) (θ t : Weight 7) :
    ‖phase L θ t‖ ≤ 6 * ‖θ‖ * ‖t‖ / L := by
  rw [phase_apply,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Index, ‖θ‖ * ‖t‖ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm θ i) (norm_le_pi_norm t i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Index,mul_assoc]

theorem wave_lipschitz {L : ℝ} (hL : 0 < L) (θ s t : Weight 7) :
    ‖wave L θ s - wave L θ t‖ ≤ 6 * ‖θ‖ * ‖s-t‖ / L := by
  rw [wave_sub_norm]
  refine le_trans ?_ (phase_norm_le hL θ (s-t))
  rw [wave,phase_apply,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem wave_lower {L : ℝ} (θ s t : Weight 7) (h : ‖phase L θ (s-t)‖ ≤ 1/2) :
    ‖phase L θ (s-t)‖ / 2 ≤ ‖wave L θ s - wave L θ t‖ := by
  rw [wave_sub_norm,wave]
  let z := phase L θ (s-t)
  have h₁ := Complex.norm_exp_sub_one_sub_id_le (show ‖z‖ ≤ 1 by linarith)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub z (Complex.exp z - 1) 0
  rw [sub_zero,sub_zero,norm_sub_rev z] at h₂
  change ‖z‖ ≤ _ at h₂
  change ‖z‖ / 2 ≤ ‖Complex.exp z - 1‖
  change ‖z‖ ≤ 1/2 at h
  nlinarith [norm_nonneg z]

end KLP.Scalar
