import KLP.Exterior.Ball

/-! Averaging a finite family of weighted samples over small coordinate balls. -/
open KLP.Haar KLP.Exterior MeasureTheory Metric Set
open scoped ENNReal Classical
noncomputable section
namespace KLP.Sampling

abbrev Coord := NCoords 7

private theorem sample_single (x : Coord) (f : Coord → ℝ) (hc : Continuous f)
    {r q ε : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q)
    (h : ∀ y ∈ closedBall x r, f x ≤ f y + ε) :
    (2*r)^21 * (q * (f x - ε)) ≤ ∫ y in closedBall x r, q * f y := by
  have hu : Continuous (fun y => q * f y) := continuous_const.mul hc
  have hi := hu.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall x r)
  have hl : ∀ y ∈ closedBall x r, q * (f x - ε) ≤ q * f y :=
    fun y hy => mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (h y hy)) hq
  have hj := setIntegral_mono_on (integrableOn_const (isCompact_closedBall x r).measure_ne_top)
    hi measurableSet_closedBall hl
  rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_pi_closedBall x hr,root_card,
    ENNReal.toReal_ofReal (by positivity)] at hj
  exact hj

variable {ι : Type}

private def thickened (x : ι → Coord) (q : ι → ℝ) (f : Coord → ℝ) (r : ℝ)
    (i : ι) (y : Coord) : ℝ :=
  (closedBall (x i) r).indicator (fun z => q i * f z) y

private theorem thickened_integrable (x : ι → Coord) (q : ι → ℝ) {f : Coord → ℝ}
    (hc : Continuous f) (r : ℝ) (i : ι) :
    Integrable (thickened x q f r i) := by
  have hu : Continuous (fun y => q i * f y) := continuous_const.mul hc
  exact (integrable_indicator_iff measurableSet_closedBall).mpr (hu.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (x i) r))

private theorem thickened_sum (S : Finset ι) (x : ι → Coord) (q : ι → ℝ) (f : Coord → ℝ)
    {r R A : ℝ} (hf : ∀ y, 0 ≤ f y) (hx : ∀ i ∈ S, ‖x i‖ + r ≤ R)
    (hm : ∀ y ∈ closedBall (0:Coord) R,
      ∑ i ∈ S.filter (fun i => y ∈ closedBall (x i) r), q i ≤ A) (y : Coord) :
    ∑ i ∈ S, thickened x q f r i y ≤
      (closedBall (0:Coord) R).indicator (fun z => A * f z) y := by
  by_cases hy : y ∈ closedBall (0:Coord) R
  · rw [indicator_of_mem hy]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm y hy) (hf y))
    rw [Finset.sum_mul,Finset.sum_filter]
    exact (Finset.sum_congr rfl fun i _ => by
      simp only [thickened,indicator_apply]).le
  · rw [indicator_of_notMem hy]
    refine (Finset.sum_eq_zero (fun i hi => ?_)).le
    apply indicator_of_notMem
    intro h
    apply hy
    rw [mem_closedBall,dist_zero_right]
    have hh := dist_triangle y (x i) 0
    rw [dist_zero_right,dist_zero_right] at hh
    exact hh.trans ((add_le_add (mem_closedBall.mp h) le_rfl).trans
      ((add_comm r _).le.trans (hx _ hi)))

theorem average (S : Finset ι) (x : ι → Coord) (q : ι → ℝ) (f : Coord → ℝ)
    {r R A A₀ ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (hc : Continuous f) (hf : ∀ y, 0 ≤ f y)
    (hq : ∀ i ∈ S, 0 ≤ q i) (ht : ∑ i ∈ S, q i ≤ A₀)
    (hx : ∀ i ∈ S, ‖x i‖ + r ≤ R)
    (hm : ∀ y ∈ closedBall (0:Coord) R,
      ∑ i ∈ S.filter (fun i => y ∈ closedBall (x i) r), q i ≤ A)
    (he : ∀ i ∈ S, ∀ y ∈ closedBall (x i) r, f (x i) ≤ f y + ε) :
    ∑ i ∈ S, q i * f (x i) ≤
      A / (2*r)^21 * (∫ y in closedBall (0:Coord) R, f y) + A₀ * ε := by
  let D := closedBall (0:Coord) R
  have hi (i : ι) (_ : i ∈ S) := thickened_integrable x q hc r i
  have hu : Continuous (fun y => A * f y) := continuous_const.mul hc
  have hv := (integrable_indicator_iff measurableSet_closedBall).mpr (hu.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0:Coord) R))
  have hs : (2*r)^21 * ∑ i ∈ S, q i * (f (x i) - ε) ≤ A * ∫ y in D, f y := by
    calc
      _ ≤ ∑ i ∈ S, ∫ y, thickened x q f r i y := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [show (fun y => thickened x q f r i y) =
          (closedBall (x i) r).indicator (fun z => q i * f z) from rfl,
          integral_indicator measurableSet_closedBall]
        exact sample_single _ _ hc hr.le (hq _ hi) (he _ hi)
      _ = ∫ y, ∑ i ∈ S, thickened x q f r i y := (integral_finsetSum S hi).symm
      _ ≤ ∫ y, D.indicator (fun z => A * f z) y :=
        integral_mono (integrable_finsetSum _ hi) hv (thickened_sum S x q f hf hx hm)
      _ = _ := by rw [integral_indicator measurableSet_closedBall,integral_const_mul]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at hs
  rw [← mul_sub] at hs
  rw [← sub_le_iff_le_add,div_mul_eq_mul_div, le_div_iff₀ (by positivity),mul_comm _ ((2*r)^21)]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right ht hε))
    (by positivity)).trans hs

end KLP.Sampling
