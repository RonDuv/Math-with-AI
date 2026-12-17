import KLP.Haar.Weights
import KLP.Renewal.Decay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! A product Gaussian on the six fundamental-weight coordinates. -/
open KLP.Haar KLP.Renewal MeasureTheory
noncomputable section
namespace KLP.Scalar

private def gaussian (a : ℝ) (n : ℕ) (θ : Weight 7) :=
  Real.exp a * ∏ i, Real.exp (-(a * (n+1) / 6) * θ i ^ 2)

private theorem gaussian_integrable {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (gaussian a n) := by
  have ht (i : Fin (7-1)) :
      Integrable (fun x : ℝ => Real.exp (-(a * (n+1)/6) * x^2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  exact (Integrable.fintype_prod (μ := fun _ => volume) ht).const_mul _

theorem decay_sq_eq (n : ℕ) : decay n ^ 2 = (((n:ℝ) + 1) ^ 3)⁻¹ := by
  have hp : 0 ≤ (n:ℝ) + 1 := by positivity
  rw [decay,← Real.rpow_mul_natCast hp,show -(3/2:ℝ) * (↑(2:ℕ)) = -(↑(3:ℕ) : ℝ) by norm_num,
    Real.rpow_neg hp, Real.rpow_natCast]

def gaussianCost (a : ℝ) : ℝ := Real.sqrt (Real.exp a * (6 * Real.pi / a) ^ 3)

theorem gaussianCost_pos {a : ℝ} (ha : 0 < a) : 0 < gaussianCost a := by
  unfold gaussianCost
  positivity

private theorem integral_gaussian_exact {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ θ, gaussian a n θ = (gaussianCost a * decay n)^2 := by
  unfold gaussian
  rw [integral_const_mul,integral_fintype_prod_volume_eq_pow
    (ι := Fin (7-1)) (fun x : ℝ => Real.exp (-(a * (n+1)/6) * x^2)),
    integral_gaussian,Fintype.card_fin, mul_pow,gaussianCost,Real.sq_sqrt (by positivity),decay_sq_eq]
  rw [show (7-1:ℕ) = 2*3 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  field_simp

private theorem gaussian_envelope {a : ℝ} (ha : 0 < a) (n : ℕ)
    (θ : Weight 7) (hθ : ‖θ‖ ≤ 1) :
    Real.exp (-(a/2)*n*‖θ‖^2)^2 ≤ gaussian a n θ := by
  have hs : ∑ i, θ i ^ 2 ≤ 6 * ‖θ‖^2 := by
    calc
      _ ≤ ∑ _ : Fin (7-1), ‖θ‖^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm θ i) _
      _ = _ := by simp
  have hm := mul_le_mul_of_nonpos_left hs (show -(a * (n+1) / 6) ≤ 0 by
    exact neg_nonpos.mpr (by positivity))
  have h1 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hθ 2) ha.le
  rw [gaussian,← Real.exp_sum,← Finset.mul_sum, ← Real.exp_add, sq (Real.exp _),
    ← Real.exp_add,Real.exp_le_exp]
  linarith

theorem integral_gaussian_bound {a δ : ℝ} (ha : 0 < a) (hδ : δ ≤ 1)
    (n : ℕ) (F : Weight 7 → ℂ) (hc : Continuous F)
    (hF : ∀ θ : Weight 7, ‖θ‖ ≤ 1 → ‖F θ‖ ≤ Real.exp (-(a/2)*n*‖θ‖^2)) :
    (∫ θ in Metric.closedBall (0 : Weight 7) δ, ‖F θ‖^2) ≤ (gaussianCost a * decay n)^2 := by
  have hi := gaussian_integrable ha n
  have hz : 0 ≤ᵐ[volume] gaussian a n := .of_forall fun θ =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [← integral_gaussian_exact ha]
  refine le_trans ?_ (setIntegral_le_integral (s := Metric.closedBall (0 : Weight 7) δ) hi hz)
  apply setIntegral_mono_on ((hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    hi.integrableOn measurableSet_closedBall
  intro θ hθ
  rw [Metric.mem_closedBall,dist_zero_right] at hθ
  exact (pow_le_pow_left₀ (norm_nonneg _) (hF θ (hθ.trans hδ)) 2).trans
    (gaussian_envelope ha n θ (hθ.trans hδ))

end KLP.Scalar
