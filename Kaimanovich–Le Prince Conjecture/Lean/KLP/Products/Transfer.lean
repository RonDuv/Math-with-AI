import KLP.Products.Average
import KLP.Scalar.Phase

/-! Product formulas for the tilted density operators. All sums use the
common coefficient of the walks leading to the same matrix. -/
open KLP.Haar KLP.Scalar MeasureTheory
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L : ℝ} (w : Walk Γ R L)

def term (n : ℕ) (g : G 7) (k : rotations 7) :=
  w.coeff n g * (jacobian g k).toReal

theorem term_nonneg (n : ℕ) (g : G 7) (k : rotations 7) : 0 ≤ w.term n g k :=
  mul_nonneg (w.coeff_nonneg n g) ENNReal.toReal_nonneg

theorem term_continuous (n : ℕ) (g : G 7) : Continuous (w.term n g) :=
  continuous_const.mul (continuous_jacobian_real g)

def D (n : ℕ) (θ : Weight 7) (k : rotations 7) : ℂ :=
  ∑ g ∈ w.products n, (w.term n g k : ℂ) * wave L θ (tOut g k)

theorem tilted_power (τ : positive 7 →* ℂ) (n : ℕ) (f : rotations 7 → ℂ) (k : rotations 7) :
    ((tiltedTransfer τ w.S w.p)^[n] f) k =
      w.avg n (fun g => tiltedPush τ g f k) := by
  induction n generalizing k with
  | zero =>
    rw [avg_zero, Function.iterate_zero_apply, tiltedPush, jacobian_eq_exp]
    simp [outputP, sigma, delta]
  | succ n ih =>
    rw [Function.iterate_succ_apply', tiltedTransfer, avg_left, avg_one]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Complex.real_smul]
    apply congrArg ((w.p g : ℂ) * ·)
    rw [tiltedPush, ih, avg, avg, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [tiltedPush_mul]
    simp only [tiltedPush, Complex.real_smul]
    ring

theorem power_formula (θ : Weight 7) (n : ℕ) (f : rotations 7 → ℂ) (k : rotations 7) :
    ((tiltedTransfer (tilt (phase L θ)) w.S w.p)^[n] f) k =
      ∑ g ∈ w.products n,
        (w.term n g k : ℂ) * wave L θ (tOut g k) * f (act g⁻¹ k) := by
  rw [tilted_power, avg]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [term, Complex.ofReal_mul, Complex.real_smul, tiltedPush,
    ← wave_weight, weight_outputP, tOut]
  ring

theorem D_power (θ : Weight 7) (n : ℕ) (k : rotations 7) :
    w.D n θ k = ((tiltedTransfer (tilt (phase L θ)) w.S w.p)^[n] (fun _ => 1)) k := by
  rw [power_formula]
  simp [D]

theorem D_add (m n : ℕ) (θ : Weight 7) (k : rotations 7) :
    w.D (m+n) θ k =
      ∑ g ∈ w.products m, (w.term m g k : ℂ) * wave L θ (tOut g k) *
        w.D n θ (act g⁻¹ k) := by
  rw [D_power, Function.iterate_add_apply, power_formula]
  simp_rw [D_power]

theorem continuous_tOut (g : G 7) : Continuous (tOut g) := (continuous_sigma g⁻¹).neg

theorem continuous_D (n : ℕ) :
    Continuous fun z : Weight 7 × rotations 7 => w.D n z.1 z.2 := by
  unfold D
  refine continuous_finsetSum _ (fun g _ => ?_)
  refine (Complex.continuous_ofReal.comp ((w.term_continuous n g).comp continuous_snd)).mul ?_
  unfold wave
  simp only [phase_apply]
  have ht : Continuous (fun z : Weight 7 × rotations 7 => tOut g z.2) :=
    (continuous_tOut g).comp continuous_snd
  fun_prop

end KLP.Shell.Walk
