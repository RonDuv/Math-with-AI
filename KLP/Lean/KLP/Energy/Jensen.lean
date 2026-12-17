import KLP.Energy.Angular
import KLP.Shell.Bounds

/-! Jensen at the output for arbitrary real tilts. -/
open KLP.Haar KLP.Scalar MeasureTheory
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L C : ℝ} {w : Walk Γ R L}

theorem D_step_norm (w : Walk Γ R L) (n : ℕ) (θ : Weight 7) (k : rotations 7) :
    ‖w.D (n+1) θ k‖ ≤
    ∑ g ∈ w.S, (w.p g * (jacobian g k).toReal) * ‖w.D n θ (act g⁻¹ k)‖ := by
  rw [D_power, Function.iterate_succ_apply', tiltedTransfer]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun g _ => ?_)
  rw [tiltedPush, ← wave_weight, D_power, norm_mul, norm_mul, norm_mul, wave_norm,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (w.p_nonneg _), abs_of_nonneg ENNReal.toReal_nonneg]
  ring

theorem D_step_sq (hb : Bounds w C) (n : ℕ) (θ : Weight 7) (k : rotations 7) :
    ‖w.D (n+1) θ k‖ ^ 2 ≤
    C * ∑ g ∈ w.S, (w.p g * (jacobian g k).toReal) * ‖w.D n θ (act g⁻¹ k)‖ ^ 2 := by
  have hn (g : G 7) : 0 ≤ w.p g * (jacobian g k).toReal :=
    mul_nonneg (w.p_nonneg _) ENNReal.toReal_nonneg
  refine (pow_le_pow_left₀ (norm_nonneg _) (w.D_step_norm n θ k) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb.angular k)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (hn _) (sq_nonneg _)))
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun g _ => hn g
  · exact fun g _ => mul_nonneg (hn g) (sq_nonneg _)
  · intro g _
    exact le_of_eq (by ring)

theorem angular_step (hb : Bounds w C) (a : ℝ) (n : ℕ) (k : rotations 7) :
    w.angular a (n+1) k ≤
    C * ∑ g ∈ w.S, (w.p g * (jacobian g k).toReal) * w.angular a n (act g⁻¹ k) := by
  have hi (g : G 7) (_ : g ∈ w.S) := (w.int_sq a n (act g⁻¹ k)).const_mul
    (w.p g * (jacobian g k).toReal)
  refine (integral_mono (w.int_sq a (n+1) k) ((integrable_finsetSum _ hi).const_mul C)
    (fun θ => D_step_sq hb n θ k)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ hi]
  simp only [integral_const_mul, angular]


theorem D_bound (hb : Bounds w C) (n : ℕ) (θ : Weight 7) (k : rotations 7) :
    ‖w.D n θ k‖ ≤ C ^ n := by
  induction n generalizing k with
  | zero => simp [D_power]
  | succ n ih =>
    have hc := hb.pos
    rw [pow_succ']
    refine (w.D_step_norm n θ k).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (hb.angular k) (by positivity)))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (ih _)
      (mul_nonneg (w.p_nonneg _) ENNReal.toReal_nonneg)

theorem angular_bound (hb : Bounds w C) (a : ℝ) (n : ℕ) (k : rotations 7) :
    w.angular a n k ≤ (Energy.window a).real Set.univ * (C ^ n) ^ 2 := by
  refine (integral_mono (w.int_sq a n k) (integrable_const ((C ^ n)^2))
    (fun θ => pow_le_pow_left₀ (norm_nonneg _) (D_bound hb n θ k) 2)).trans_eq ?_
  rw [integral_const, smul_eq_mul]

end KLP.Shell.Walk
