import KLP.Energy.Finite
import KLP.Products.Transfer

/-! Energy on a set of output frames. -/
open KLP.Haar KLP.Scalar KLP.Energy MeasureTheory Metric Set
open scoped ComplexConjugate KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L : ℝ} (w : Walk Γ R L)

def angular (a : ℝ) (n : ℕ) (k : rotations 7) :=
  ∫ θ, ‖w.D n θ k‖ ^ 2 ∂Energy.window a

def energy (a : ℝ) (n : ℕ) := ∫ k, w.angular a n k ∂rotationHaar 7

theorem angular_nonneg (a : ℝ) (n : ℕ) (k : rotations 7) : 0 ≤ w.angular a n k :=
  integral_nonneg fun _ => sq_nonneg _

theorem energy_nonneg (a : ℝ) (n : ℕ) : 0 ≤ w.energy a n :=
  integral_nonneg (w.angular_nonneg a n)

theorem cont_sq (n : ℕ) :
    Continuous (fun z : rotations 7 × Weight 7 => ‖w.D n z.2 z.1‖ ^ 2) :=
  ((w.continuous_D n).comp continuous_swap).norm.pow 2

theorem window_restrict (a : ℝ) :
    (Energy.window a).restrict (closedBall 0 (2*a)) = Energy.window a :=
  Measure.restrict_eq_self_of_ae_mem (by
    simpa only [mem_closedBall, dist_zero_right] using window_ae a)

theorem continuous_angular (a : ℝ) (n : ℕ) : Continuous (w.angular a n) := by
  unfold angular
  rw [← window_restrict a]
  exact continuous_parametric_integral_of_continuous
    (f := fun k θ => ‖w.D n θ k‖ ^ 2) (w.cont_sq n) (isCompact_closedBall _ _)

theorem angular_integrable (a : ℝ) (n : ℕ) : Integrable (w.angular a n) (rotationHaar 7) :=
  integrable_rotation (w.continuous_angular _ _)

theorem int_sq (a : ℝ) (n : ℕ) (k : rotations 7) :
    Integrable (fun θ => ‖w.D n θ k‖ ^ 2) (Energy.window a) := by
  simp_rw [square_eq, D]
  exact pair_integrable _ _ _ _ _ _ _ _

theorem energy_eq (a : ℝ) (n : ℕ) : w.energy a n =
    ∫ θ, ∫ k, ‖w.D n θ k‖ ^ 2 ∂rotationHaar 7 ∂Energy.window a := by
  refine integral_integral_swap ?_
  rw [← window_restrict a, ← Measure.restrict_univ (μ := rotationHaar 7), Measure.prod_restrict]
  exact (w.cont_sq n).continuousOn.integrableOn_compact
    (isCompact_univ.prod (isCompact_closedBall _ _))


theorem crossed_le (a : ℝ) (m n : ℕ) (k : rotations 7) :
    (∑ g ∈ w.products m, ∑ h ∈ w.products n,
      w.term m g k * w.term n h k * kernel a L (tOut g k - tOut h k))
    ≤ w.angular a m k + w.angular a n k := by
  rw [← pair_identity a L (w.products m) (w.products n)
      (fun g => w.term m g k) (fun h => w.term n h k)
      (fun g => tOut g k) (fun h => tOut h k),
    angular, angular, ← integral_add (w.int_sq a m k) (w.int_sq a n k)]
  exact integral_mono (pair_integrable _ _ _ _ _ _ _ _) ((w.int_sq a m k).add (w.int_sq a n k))
    (fun θ => pair_le_square (w.D m θ k) (w.D n θ k))

end KLP.Shell.Walk
