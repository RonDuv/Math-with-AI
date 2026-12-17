import Lengths.DistanceBasic

/-!
# The topology and properness of the global chart metric

Continuity of speed at a zero velocity controls short straight segments.
The exponential displacement estimate controls the inverse chart and shows
that metric balls are contained in images of compact coordinate balls.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace Lengths.ChartMetric
variable {n : ℕ} (M : ChartMetric n)

theorem length_le_of_speed_le {γ : ℝ → Vec n} (hc : ContDiff ℝ 1 γ) {r : ℝ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, M.speed (γ t) (deriv γ t) ≤ r) : M.length γ ≤ r := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((M.continuous_curve_speed hc).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) hs
  simpa only [length, intervalIntegral.integral_const, sub_zero, one_smul] using h

theorem dist_le_length {γ : ℝ → Vec n} (hc : ContDiff ℝ 1 γ) :
    dist (M.point (γ 0)) (M.point (γ 1)) ≤ M.length γ :=
  M.rawDist_le (M.broken_curve hc 0)

theorem continuous_point : Continuous M.point := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.continuous_iff.mp M.continuous_speed (x, 0)
    (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  rw [dist_comm]
  apply lt_of_le_of_lt (M.rawDist_le (M.broken_segment x y 0))
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply M.length_le_of_speed_le (segment_smooth x y)
  intro t ht
  rw [deriv_segment]
  rw [dist_eq_norm] at hy
  have hp : dist (segment x y t, y - x) (x, 0) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_eq_norm, segment, add_sub_cancel_left, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact max_lt ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy) hy
  have hs := hu (segment x y t, y - x) hp
  simpa only [Real.dist_eq, speed_zero, sub_zero, abs_of_nonneg (M.speed_nonneg _ _)]
    using hs.le

theorem continuous_coord : Continuous (Point.coord : M.Point → Vec n) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  have hfun : Continuous (fun t : ℝ => (1 + ‖x.coord‖) * Real.exp (M.C * t)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  obtain ⟨δ, hδ, hu⟩ := Metric.continuous_iff.mp hfun 0 ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hd : dist (dist x y) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm x y]
    exact hy
  have hs := hu _ hd
  simp only [Real.dist_eq, mul_zero, Real.exp_zero, mul_one] at hs
  rw [dist_eq_norm]
  linarith only [M.dist_growth x y, (abs_lt.mp hs).2]

/-- The identity of the underlying coordinates seen as a homeomorphism. -/
def homeomorph : Vec n ≃ₜ M.Point where
  toFun := M.point
  invFun := Point.coord
  left_inv := M.coord_point
  right_inv := M.point_coord
  continuous_toFun := M.continuous_point
  continuous_invFun := M.continuous_coord

instance : ContractibleSpace M.Point :=
  M.homeomorph.contractibleSpace_iff.mp inferInstance

theorem simplyConnected : SimplyConnectedSpace M.Point := inferInstance

instance : ProperSpace M.Point where
  isCompact_closedBall x r := by
    let R := (1 + ‖x.coord‖) * Real.exp (M.C * r)
    apply ((isCompact_closedBall x.coord R).image M.continuous_point).of_isClosed_subset
      Metric.isClosed_closedBall
    intro y hy
    refine ⟨y.coord, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hd : dist x y ≤ r := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hy
    have hh : (1 + ‖x.coord‖) * Real.exp (M.C * dist x y) ≤ R :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hd M.C_pos.le)) (by positivity)
    linarith only [M.dist_growth x y, hh, norm_nonneg x.coord]

theorem complete : CompleteSpace M.Point := inferInstance

theorem patch_range (conn : Vec n → Vec n → Vec n → Vec n) :
    (M.patch conn).place '' (M.patch conn).dom = univ := by
  exact eq_univ_of_forall fun x => ⟨x.coord, mem_univ _, rfl⟩

theorem overlap (conn : Vec n → Vec n → Vec n → Vec n) :
    Overlap (M.patch conn) (M.patch conn) := by
  constructor
  · intro k
    exact (contDiff_id : ContDiff ℝ k (id : Vec n → Vec n)).contDiffOn
  · intro p _ u v
    change M.g p u v = M.g p (fderiv ℝ id p u) (fderiv ℝ id p v)
    rw [fderiv_id]
    rfl

theorem localMetric {a b : ℝ} (conn : Vec n → Vec n → Vec n → Vec n)
    (hs : ∀ (k : ℕ) (u v : Vec n),
      ContDiff ℝ k (fun p => M.g p u v) ∧ ContDiff ℝ k (fun p => conn p u v))
    (hp : ∀ p, AtPoint (M.patch conn) a b p) : LocalMetric (M.patch conn) a b := by
  refine ⟨isOpen_univ, ?_, M.continuous_point.continuousOn, M.continuous_coord.continuousOn,
    fun _ _ => rfl, ?_, fun p _ => hp p⟩
  · rw [M.patch_range]
    exact isOpen_univ
  · exact fun k u v => ⟨(hs k u v).1.contDiffOn, (hs k u v).2.contDiffOn⟩

theorem pinched_of_localMetric {a b : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hab : a ≤ b)
    (conn : Vec n → Vec n → Vec n → Vec n)
    (hlocal : LocalMetric (M.patch conn) a b) : Pinched M.Point := by
  exact ⟨n, a, b, M.atlas conn, hn, ha, hab, fun x => ⟨0, x.coord, mem_univ _, rfl⟩,
    fun _ => hlocal, fun _ _ => M.overlap conn, M.induced conn⟩

theorem pinched {a b : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hab : a ≤ b)
    (conn : Vec n → Vec n → Vec n → Vec n)
    (hs : ∀ (k : ℕ) (u v : Vec n),
      ContDiff ℝ k (fun p => M.g p u v) ∧ ContDiff ℝ k (fun p => conn p u v))
    (hp : ∀ p, AtPoint (M.patch conn) a b p) : Pinched M.Point :=
  M.pinched_of_localMetric hn ha hab conn (M.localMetric conn hs hp)

end Lengths.ChartMetric
end
