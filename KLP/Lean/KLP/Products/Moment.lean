import KLP.Products.Size
import KLP.Shell.Bounds

/-! A one-sided deviation on an arbitrary fixed input controls the
deviation of the Cartan profile too. -/
open KLP.Haar KLP.Exterior
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

theorem center_add (R S : ℝ) : center (R+S) = center R + center S := by
  ext i
  exact mul_add _ _ _

def deviation (t : ℝ) (g : G 7) (k : K) :=
  max ‖kappa g - center t‖ ‖sigma g k - center t‖

theorem deviation_mul (r t : ℝ) (g h : G 7) (k : K) :
    deviation (r+t) (g*h) k ≤ deviation r g (act h k) + deviation t h k := by
  have hσ : ‖sigma (g*h) k - center (r+t)‖ ≤
      deviation r g (act h k) + deviation t h k := by
    rw [sigma_mul, center_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  refine max_le ?_ hσ
  have hp := (norm_nonneg _).trans hσ
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor
  · have hl := (norm_le_pi_norm (sigma (g*h) k - center (r+t)) i).trans hσ
    rw [Pi.sub_apply, Real.norm_eq_abs] at hl
    exact (abs_le.mp hl).1.trans (sub_le_sub (sigma_le_kappa (g*h) k i) le_rfl)
  · have hi (u : ℝ) (x : G 7) (y : K) : kappa x i - center u i ≤ deviation u x y :=
      (le_abs_self _).trans ((norm_le_pi_norm (kappa x - center u) i).trans (le_max_left _ _))
    rw [center_add, Pi.add_apply]
    linarith [hi r g (act h k), hi t h k, gauge.mul_le g h i]

namespace Walk

variable {Γ : Subgroup (G 7)} {R L C : ℝ} {w : Walk Γ R L}

theorem deviation_step {g : G 7} (hg : g ∈ w.S) (k : K) :
    deviation R g k ≤ L + dIn g k := by
  refine max_le ((w.shell _ hg).le.trans (le_add_of_nonneg_right (dIn_nonneg _ _))) ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (kappa g) _).trans ?_
  rw [norm_sub_rev, add_comm]
  exact add_le_add (w.shell _ hg).le (dIn_dist _ _)


theorem avg_mono (w : Walk Γ R L) {n : ℕ} {f F : G 7 → ℝ}
    (h : ∀ g ∈ w.products n, f g ≤ F g) : w.avg n f ≤ w.avg n F :=
  Finset.sum_le_sum fun _ hg => mul_le_mul_of_nonneg_left (h _ hg) (w.coeff_nonneg _ _)

theorem avg_mul (w : Walk Γ R L) (n : ℕ) (a : ℝ) (f : G 7 → ℝ) :
    w.avg n (fun g => a * f g) = a * w.avg n f := w.avg_smul _ _ _

theorem avg_mul_right (w : Walk Γ R L) (n : ℕ) (f : G 7 → ℝ) (a : ℝ) :
    w.avg n (fun g => f g * a) = w.avg n f * a := by
  simp only [avg, smul_eq_mul, Finset.sum_mul, mul_assoc]

def excess (R L : ℝ) (n : ℕ) (k : K) (g : G 7) :=
  Real.exp ((deviation (R*n) g k - L*n)/8)

theorem excess_step (n : ℕ) (k : K) {s : G 7} (hs : s ∈ w.S) (h : G 7) :
    excess R L (n+1) k (s*h) ≤
      Real.exp (dIn s (act h k) / 8) * excess R L n k h := by
  rw [excess, excess, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  rw [show R*((n:ℝ)+1) = R+R*n by ring]
  linarith [deviation_mul R (R*n) s h k, deviation_step hs (act h k)]


theorem excess_moment (hb : Bounds w C) (n : ℕ) (k : K) :
    w.avg n (excess R L n k) ≤ C ^ n := by
  induction n with
  | zero =>
    rw [avg_zero]
    have hc : center 0 = 0 := by ext i; simp [center]
    simp [excess, deviation, hc, sigma]
  | succ n ih =>
    rw [avg_left, avg_comm, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hb.pos.le)
    rw [← avg_mul]
    refine w.avg_mono fun h _ => ?_
    have hm := mul_le_mul_of_nonneg_right (hb.moment (act h k))
      (show 0 ≤ excess R L n k h from (Real.exp_pos _).le)
    refine le_trans ?_ hm
    rw [avg_one, Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (excess_step n k hs h) (w.p_nonneg _)

end Walk
end KLP.Shell
