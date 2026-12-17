import Occupation10.Block
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A quantitative one-variable inequality for a local superharmonic function. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Occupation10

private def comp (x : ℝ) :=
  (1 + x) ^ (1/32 : ℝ) * (1 - x/32 + 11/640 * x^2)
private def slope (x : ℝ) :=
  (1 + x) ^ ((1/32 : ℝ) - 1) * (11/5120 + 143/4096 * x) * x

private theorem comp_deriv {x : ℝ} (hx : -1/100 ≤ x) :
    HasDerivAt comp (slope x) x := by
  have hpos : 0 < 1 + x := by linarith
  have h1 := ((hasDerivAt_id' x).const_add (1:ℝ)).rpow_const
    (p := (1/32:ℝ)) (Or.inl hpos.ne')
  have h2 := ((hasDerivAt_id' x).div_const 32).const_sub (1:ℝ)
  have h3 := ((hasDerivAt_id' x).pow 2).const_mul (11/640:ℝ)
  convert h1.mul (h2.add h3) using 1
  · rfl
  unfold slope
  simp only [Pi.pow_apply, Nat.cast_ofNat, Pi.add_apply]
  rw [Real.rpow_sub_one hpos.ne']
  field_simp
  ring

private theorem comp_min {x : ℝ} (hx : |x| ≤ 1/100) :
    1 ≤ comp x := by
  have h : -(1/100) ≤ x ∧ x ≤ 1/100 := abs_le.mp hx
  have hzero : comp 0 = 1 := by simp [comp]
  rw [← hzero]
  rcases le_total 0 x with h0|h0
  · have hd : ∀ y ∈ Set.Icc 0 x, HasDerivAt comp (slope y) y :=
      fun _ hy => comp_deriv (le_trans (by norm_num) hy.1)
    have hp : ∀ y ∈ interior (Set.Icc 0 x), 0 ≤ slope y := by
      intro y hy
      have := (interior_subset hy).1
      unfold slope
      positivity
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) hp
      (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0
  · have hd : ∀ y ∈ Set.Icc x 0, HasDerivAt comp (slope y) y :=
      fun _ hy => comp_deriv (by linarith only [h.1, hy.1])
    have hp : ∀ y ∈ interior (Set.Icc x 0), slope y ≤ 0 := by
      intro y hy
      have hm := interior_subset hy
      unfold slope
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.rpow_nonneg (by linarith only [h.1, hm.1]) _)
          (by linarith only [h.1, hm.1])) hm.2
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) hp
      (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0

def weight (t q : ℝ) : ℝ := (t^2 / (t^2 + q)) ^ (1/32 : ℝ)

theorem weight_bounds {t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q) :
    0 ≤ weight t q ∧ weight t q ≤ 1 := by
  constructor
  · unfold weight; positivity
  · exact Real.rpow_le_one (by positivity) (div_le_one_of_le₀
      (le_add_of_nonneg_right hq) (by positivity)) (by norm_num)

theorem weight_near {t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q) (hn : q ≤ t^2) :
    1/2 ≤ weight t q := by
  have h1 : (1:ℝ)/2 ≤ t^2/(t^2+q) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2 := div_le_one_of_le₀ (le_add_of_nonneg_right (a := t^2) hq) (by positivity)
  refine h1.trans ?_
  unfold weight
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < t^2 / (t^2+q)) h2
      (by norm_num : (1:ℝ)/32 ≤ 1)

theorem weight_step {t q d : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (hd : |d/(t^2+q)| ≤ 1/100) :
    weight t (q+d) ≤ weight t q *
      (1 - d/(t^2+q)/32 + 11/640 * (d/(t^2+q))^2) := by
  have hp : 0 < 1 + d/(t^2+q) := by linarith only [(abs_le.mp hd).1]
  have heq : t^2 / (t^2 + (q+d)) = (t^2/(t^2+q)) / (1+d/(t^2+q)) := by
    rw [div_div, mul_add, mul_one, mul_div_cancel₀ _ (by positivity), add_assoc]
  unfold weight
  rw [heq, Real.div_rpow (by positivity) hp.le, div_le_iff₀ (by positivity), mul_assoc,
    mul_comm (1 - _ + _)]
  exact le_mul_of_one_le_right (by positivity) (comp_min hd)

theorem weight_far {t d M : ℝ} (ht : 0 < t) (hM : 0 < M) (hd : M^16 * t ≤ d) :
    weight t (d^2) ≤ 1/M := by
  have hsq := pow_le_pow_left₀ (by positivity) hd 2
  rw [mul_pow, ← pow_mul, show 16*2 = 32 by decide] at hsq
  have hpow : weight t (d^2) ^ (32:ℕ) = t^2/(t^2+d^2) := by
    simpa only [Nat.cast_ofNat, one_div, weight] using
      Real.rpow_inv_natCast_pow (show 0 ≤ t^2/(t^2+d^2) by positivity) (by decide : 32 ≠ 0)
  apply le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity)
  rw [hpow, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hsq, sq_nonneg t]

end Occupation10
