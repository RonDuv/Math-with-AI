import KLP.Scalar.Angular
import KLP.Products.Transfer

/-! Duality for the real Markov operator on frames. -/
open KLP.Haar KLP.Exterior KLP.Scalar MeasureTheory
open scoped KLP.Haar.Borel QuotientGroup
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L C : ℝ} (w : Walk Γ R L)

theorem primal_nonneg {f : K → ℝ} (hf : ∀ x, 0 ≤ f x) (x : K) : 0 ≤ primal w f x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (w.p_nonneg _) (hf _)

theorem continuous_primal {f : K → ℝ} (hf : Continuous f) : Continuous (primal w f) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (hf.comp (continuous_act _))

theorem iter_nonneg {f : K → ℝ} (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : K) :
    0 ≤ (primal w)^[n] f x := by
  induction n generalizing x with
  | zero => exact hf _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact w.primal_nonneg ih x

theorem continuous_iter {f : K → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous ((primal w)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact w.continuous_primal ih

variable [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]

theorem dual (F f : K → ℝ) (hF : Continuous F) (hf : Continuous f) :
    ∫ k, f k * (∑ g ∈ w.S,
      (w.p g * (jacobian g k).toReal) * F (act g⁻¹ k)) ∂rotationHaar 7 =
    ∫ k, primal w f k * F k ∂rotationHaar 7 := by
  have hi (g : G 7) (_ : g ∈ w.S) : Integrable
      (fun k => f k * (w.p g * (jacobian g k).toReal * F (act g⁻¹ k))) (rotationHaar 7) :=
    integrable_rotation (hf.mul ((continuous_const.mul
      (continuous_jacobian_real _)).mul (hF.comp (continuous_act _))))
  have hi' (g : G 7) (_ : g ∈ w.S) : Integrable
      (fun k => w.p g * f (act g k) * F k) (rotationHaar 7) :=
    integrable_rotation ((continuous_const.mul (hf.comp (continuous_act _))).mul hF)
  simp only [primal, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ hi, integral_finsetSum _ hi']
  refine Finset.sum_congr rfl fun g _ => ?_
  have he := setIntegral_pushDensity Γ g (fun k => w.p g * f (act g k) * F k)
    (U := Set.univ) MeasurableSet.univ
  rw [Set.preimage_univ, setIntegral_univ, setIntegral_univ] at he
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)) he
  rw [pushDensity, ← act_mul, mul_inv_cancel, act_one]
  ring


variable {w}

theorem mean_primal (hb : Bounds w C) {f : K → ℝ} (hf : Continuous f) (hf' : ∀ k, 0 ≤ f k) :
    (∫ k, primal w f k ∂rotationHaar 7) ≤ C * ∫ k, f k ∂rotationHaar 7 := by
  have he := w.dual (fun _ => 1) f continuous_const hf
  simp only [mul_one] at he
  rw [← he, ← integral_const_mul]
  refine integral_mono (integrable_rotation (hf.mul (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_jacobian_real _)))) ((integrable_rotation hf).const_mul _) ?_
  intro k
  exact (mul_le_mul_of_nonneg_left (hb.angular k) (hf' k)).trans_eq (mul_comm _ _)

theorem mean_iter (hb : Bounds w C) {f : K → ℝ} (hf : Continuous f) (hf' : ∀ k, 0 ≤ f k)
    (n : ℕ) :
    (∫ k, (primal w)^[n] f k ∂rotationHaar 7) ≤ C ^ n * ∫ k, f k ∂rotationHaar 7 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (mean_primal hb (w.continuous_iter hf n) (w.iter_nonneg hf' n)).trans
      (mul_le_mul_of_nonneg_left ih hb.pos.le)

theorem iter_uniform (hb : Bounds w C) (hc : C ≤ Real.exp (R/32)) {A : ℝ} (ha : 0 ≤ A)
    {f : K → ℝ} (hf : Continuous f) (hf' : ∀ k, 0 ≤ f k) (hf'' : Holder f A)
    (n : ℕ) (x : K) :
    (primal w)^[n] f x ≤ C ^ n * (∫ k, f k ∂rotationHaar 7) + Real.exp (-R*n/32) * A * 12 := by
  let g := (primal w)^[n] f
  let d := Real.exp (-R*n/32) * A * 12
  have h (k : K) : g x - d ≤ g k := by
    have he := (primal_holder_exp hb hc ha hf'' n x k).trans
      (mul_le_mul_of_nonneg_left (sep_le _ _) (by positivity))
    exact sub_le_comm.mp ((le_abs_self _).trans he)
  have hp := integral_mono (μ := rotationHaar 7) (integrable_const (g x - d))
    (integrable_rotation (w.continuous_iter hf n)) h
  rw [integral_const, measureReal_def, rotationHaar_univ, ENNReal.toReal_one, one_smul] at hp
  exact sub_le_iff_le_add.mp (hp.trans (mean_iter hb hf hf' n))

end KLP.Shell.Walk
