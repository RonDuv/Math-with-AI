import KLP.Scalar.Integrated
import KLP.Products.Transfer
import KLP.Energy.Window

/-! Scalar bound for the finite sum formulation and the actual energy window. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Renewal KLP.Energy MeasureTheory Filter
open scoped KLP.Haar.Borel ENNReal QuotientGroup
noncomputable section
namespace KLP.Scalar

variable {R L C a : ℝ} {Γ : Subgroup (G 7)} {w : Walk Γ R L}

theorem window_le_cube (ha : 0 ≤ a) (ha' : 2*a ≤ 1) : Energy.window a ≤ cube (2*a) := by
  refine (window_dom a).trans ?_
  have hm : cube a Set.univ ≤ 1 := by
    rw [cube_mass ha]
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by positivity) ha')
  apply Measure.le_iff.mpr
  intro s _
  rw [smul_apply,smul_eq_mul]
  exact (mul_le_mul_left hm _).trans_eq (one_mul _)

theorem omega_D (w : Walk Γ R L) (n : ℕ) (θ : Weight 7) :
    omega w n θ = ∫ x, w.D n θ x ∂rotationHaar 7 := by
  simp only [Walk.D_power,omega]

theorem integrable_omega_window (w : Walk Γ R L) (n : ℕ)
    (ha : 0 ≤ a) (ha' : 2*a ≤ 1) :
    Integrable (fun θ => ‖omega w n θ‖ ^ 2) (Energy.window a) :=
  (integrable_omega_sq w n (2*a)).mono_measure (window_le_cube ha ha')

variable [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]

theorem omega_window (h : Prepared w C) (n : ℕ) (ha : 0 ≤ a) (ha' : 2*a ≤ 1) :
    (∫ θ, ‖omega w n θ‖ ^ 2 ∂Energy.window a) ≤ (gaussianCost (gap C) * decay n)^2 := by
  exact (integral_mono_measure (window_le_cube ha ha') (.of_forall fun _ => sq_nonneg _)
    (integrable_omega_sq w n (2*a))).trans (omega_integral h n ha')

theorem D_mean_window (h : Prepared w C) (n : ℕ) (ha : 0 ≤ a) (ha' : 2*a ≤ 1) :
    (∫ θ, ‖∫ x, w.D n θ x ∂rotationHaar 7‖ ^ 2 ∂Energy.window a) ≤
      (gaussianCost (gap C) * decay n)^2 := by
  simpa only [omega_D] using omega_window h n ha ha'

end KLP.Scalar
