import KLP.Sampling.Average
import KLP.Exterior.Sensitivity
import KLP.Shell.Data

/-! An inverse-coordinate sample bound with its exact exponential losses. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory Metric Set
open scoped Classical
noncomputable section
namespace KLP.Sampling

def meshCost : ℝ := 32*chartConst + 5

theorem meshCost_ge : 5 ≤ meshCost := by
  rw [meshCost]
  linarith [chartConst_nonneg]

theorem meshCost_pos : 0 < meshCost := by linarith [meshCost_ge]

def smallRadius (T b : ℝ) := Real.exp (-T-meshCost*(1+b))/2

theorem smallRadius_pos (T b : ℝ) : 0 < smallRadius T b := half_pos (Real.exp_pos _)

theorem smallRadius_le {T b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) : smallRadius T b ≤ 1 := by
  have hn : -T-meshCost*(1+b) ≤ 0 :=
    sub_nonpos.mpr ((neg_nonpos.mpr hT).trans (mul_nonneg meshCost_pos.le (by positivity)))
  rw [smallRadius]
  linarith [Real.exp_le_one_iff.mpr hn]

private theorem chart_cost {b : ℝ} (hb : 0 ≤ b) :
    chartConst * (2 * Real.exp b)^5 ≤ Real.exp (meshCost*(1+b)) := by
  have h₁ : chartConst * 2^5 ≤ Real.exp meshCost := by
    have ht := Real.add_one_le_exp meshCost
    unfold meshCost at *
    linarith
  have h₂ : (Real.exp b)^5 ≤ Real.exp (meshCost*b) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    exact mul_le_mul_of_nonneg_right meshCost_ge hb
  rw [mul_pow,← mul_assoc,mul_add meshCost,mul_one,Real.exp_add]
  exact mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos _).le

theorem smallRadius_chart {b T : ℝ} (hb : 0 ≤ b) (x : K) {v y : Coord}
    (hv : ‖v‖ ≤ Real.exp b) (hy : ‖y‖ ≤ 2*Real.exp b)
    (h : y ∈ closedBall v (smallRadius T b)) :
    flagDist (chart x v) (chart x y) ≤ Real.exp (-T)/2 := by
  have h₁ := Real.one_le_exp_iff.mpr hb
  have h₂ : ‖v-y‖ ≤ smallRadius T b := by
    rw [← dist_eq_norm,dist_comm]
    exact mem_closedBall.mp h
  have ht := chart_lipschitz x v y (by linarith : 1 ≤ 2*Real.exp b) (by linarith) hy
  refine ht.trans ((mul_le_mul (chart_cost hb) h₂ (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq ?_)
  rw [smallRadius,← mul_div_assoc,← Real.exp_add,add_sub_cancel]

private theorem input_defect {g : G 7} {x : K} {b : ℝ} (hb : dIn g x ≤ b)
    (i : Index) : kappa g i - sigma g x i ≤ b :=
  (le_abs_self _).trans ((norm_le_pi_norm (kappa g - sigma g x) i).trans
    ((dIn_dist g x).trans hb))

theorem inverseCoord_bound {g : G 7} {x : K} {b : ℝ} (hb : dIn g x ≤ b) :
    ‖inverseCoord g x‖ ≤ Real.exp b :=
  inverseCoord_le g x (input_defect hb)

theorem nearby_forces_good {g : G 7} {b T : ℝ} (hb : 0 ≤ b) (x : K)
    (hd : dIn g x ≤ b) (hs : Regular (kappa g) (b + T + Real.log 48))
    {y : Coord} (hy : ‖y‖ ≤ 2*Real.exp b)
    (h : y ∈ closedBall (inverseCoord g x) (smallRadius T b)) :
    ∀ z ∈ good g⁻¹, flagDist (act g⁻¹ z) (chart x y) ≤ Real.exp (-T) := by
  intro z hz
  have h₁ := inverse_good_chart_dist g x hs (input_defect hd) hz
  rw [show b - (b + T + Real.log 48) = -T - Real.log 48 by ring,
    Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ) < 48)] at h₁
  have h₂ := smallRadius_chart hb x (inverseCoord_bound hd) hy h
  exact (flagDist_triangle _ (chart x (inverseCoord g x)) _).trans (by linarith)

private theorem ratio (A b T : ℝ) :
    A * Real.exp (-T)^21 / (2 * smallRadius T b)^21 =
      Real.exp (21*meshCost*(1+b)) * A := by
  rw [smallRadius,two_mul,add_halves,
    mul_div_assoc,← div_pow,← Real.exp_sub,← Real.exp_nat_mul]
  norm_num
  rw [mul_comm A]
  congr 2
  ring

/-- Average over tiny coordinate balls and use the local mass of inverse good images. -/
theorem sample (S : Finset (G 7)) (x : K) (q : G 7 → ℝ) (f : Coord → ℝ)
    {b T A A₀ ε : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hc : Continuous f) (hf : ∀ y, 0 ≤ f y)
    (hq : ∀ g ∈ S, 0 ≤ q g) (ht : ∑ g ∈ S, q g ≤ A₀)
    (hd : ∀ g ∈ S, dIn g x ≤ b)
    (hs : ∀ g ∈ S, Regular (kappa g) (b + T + Real.log 48))
    (hm : ∀ y : K,
      ∑ g ∈ S.filter (fun g => ∀ z ∈ good g⁻¹, flagDist (act g⁻¹ z) y ≤ Real.exp (-T)),
        q g ≤ A * Real.exp (-T)^21)
    (he : ∀ g ∈ S, ∀ y : Coord, ‖y - inverseCoord g x‖ ≤ Real.exp (-T-meshCost*(1+b)) →
        f (inverseCoord g x) ≤ f y + ε) :
    ∑ g ∈ S, q g * f (inverseCoord g x) ≤
      Real.exp (21*meshCost*(1+b)) * A *
        (∫ y in closedBall (0:Coord) (2*Real.exp b), f y) + A₀ * ε := by
  rw [← ratio A b T]
  refine average S (fun g => inverseCoord g x) q f (smallRadius_pos _ _) hε hc hf hq ht ?_ ?_ ?_
  · intro g hg
    linarith [inverseCoord_bound (hd g hg),smallRadius_le hT hb,Real.one_le_exp_iff.mpr hb]
  · intro y hy
    rw [mem_closedBall,dist_zero_right] at hy
    refine le_trans ?_ (hm (chart x y))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro g hg
      obtain ⟨hg₁,hg₂⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨hg₁,nearby_forces_good hb x (hd g hg₁) (hs g hg₁) hy hg₂⟩
    · exact fun g hg _ => hq g (Finset.mem_filter.mp hg).1
  · intro g hg y hy
    apply he g hg
    rw [mem_closedBall,dist_eq_norm,smallRadius] at hy
    exact hy.trans (half_le_self (Real.exp_pos _).le)

end KLP.Sampling
