import KLP.Products.Dual
import KLP.Energy.Jensen

/-! Transport of the nonnegative real-tilt energy under the primal walk. -/
open KLP.Haar KLP.Exterior KLP.Scalar MeasureTheory
open scoped KLP.Haar.Borel QuotientGroup
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]
    {R L C : ℝ} {w : Walk Γ R L}

theorem energy_step (hb : Bounds w C) (a : ℝ) (n : ℕ)
    {f : K → ℝ} (hf : Continuous f) (hf' : ∀ k, 0 ≤ f k) :
    (∫ k, f k * w.angular a (n+1) k ∂rotationHaar 7)
    ≤ C * ∫ k, primal w f k * w.angular a n k ∂rotationHaar 7 := by
  rw [← w.dual _ _ (w.continuous_angular a n) hf, ← integral_const_mul]
  apply integral_mono
  · exact integrable_rotation (hf.mul (w.continuous_angular _ _))
  · refine integrable_rotation (continuous_const.mul (hf.mul (continuous_finsetSum _ fun g _ =>
      (continuous_const.mul (continuous_jacobian_real g)).mul ?_)))
    exact (w.continuous_angular _ _).comp (continuous_act _)
  intro k
  dsimp only
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (angular_step hb a n k) (hf' k)

theorem energy_iter (hb : Bounds w C) (a : ℝ) (n s : ℕ)
    {f : K → ℝ} (hf : Continuous f) (hf' : ∀ k, 0 ≤ f k) :
    (∫ k, f k * w.angular a (n+s) k ∂rotationHaar 7)
    ≤ C ^ s * ∫ k, (primal w)^[s] f k * w.angular a n k ∂rotationHaar 7 := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc, Function.iterate_succ_apply]
    exact (energy_step hb a (n+s) hf hf').trans
      (mul_le_mul_of_nonneg_left (ih (w.continuous_primal hf) (w.primal_nonneg hf')) hb.pos.le)

theorem energy_on (hb : Bounds w C) (a : ℝ) (n s : ℕ)
    {f : K → ℝ} (hf : Continuous f) (hf' : ∀ k, 0 ≤ f k)
    {U : Set K} (hU : MeasurableSet U) (hu : ∀ k ∈ U, 1 ≤ f k)
    {A : ℝ} (hA : ∀ k, (primal w)^[s] f k ≤ A) :
    (∫ k in U, w.angular a (n+s) k ∂rotationHaar 7)
    ≤ C ^ s * (A * w.energy a n) := by
  rw [← integral_indicator hU]
  have hc := hb.pos
  refine le_trans ?_ ((energy_iter hb a n s hf hf').trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · refine integral_mono ((w.angular_integrable _ _).indicator hU)
      (integrable_rotation (hf.mul (w.continuous_angular _ _))) ?_
    intro k
    by_cases hk : k ∈ U
    · rw [Set.indicator_of_mem hk]
      exact le_mul_of_one_le_left (w.angular_nonneg _ _ _) (hu k hk)
    · rw [Set.indicator_of_notMem hk]
      exact mul_nonneg (hf' _) (w.angular_nonneg _ _ _)
  · rw [energy, ← integral_const_mul]
    exact integral_mono (integrable_rotation ((w.continuous_iter hf s).mul
      (w.continuous_angular _ _))) ((w.angular_integrable _ _).const_mul _)
      fun k => mul_le_mul_of_nonneg_right (hA k) (w.angular_nonneg _ _ _)

end KLP.Shell.Walk
