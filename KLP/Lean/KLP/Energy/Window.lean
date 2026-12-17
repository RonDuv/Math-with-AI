import KLP.Scalar.Phase
import Mathlib.MeasureTheory.Integral.Prod

/-! A small real-tilt window with nonnegative characteristic function.
It is the Lebesgue measure of a box convolved with its reflection. -/
open KLP.Haar MeasureTheory Metric Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Energy

def cube (a : ℝ) : Measure (Weight 7) := volume.restrict (closedBall 0 a)

instance cube_finite (a : ℝ) : IsFiniteMeasure (cube a) :=
  ⟨by rw [cube, Measure.restrict_apply_univ]
      exact (isCompact_closedBall _ _).measure_lt_top⟩

def diff (z : Weight 7 × Weight 7) := z.1 - z.2

theorem continuous_diff : Continuous diff := continuous_fst.sub continuous_snd

def window (a : ℝ) : Measure (Weight 7) :=
  ((cube a).prod (cube a)).map diff

instance window_finite (a : ℝ) : IsFiniteMeasure (window a) :=
  Measure.isFiniteMeasure_map _ _

variable {a : ℝ}

theorem cube_mass (ha : 0 ≤ a) : cube a univ = ENNReal.ofReal ((2*a)^6) := by
  rw [cube, Measure.restrict_apply_univ, Real.volume_pi_closedBall _ ha]
  simp

theorem window_mass (ha : 0 ≤ a) : (window a).real univ = ((2*a)^6)^2 := by
  rw [measureReal_def, window, Measure.map_apply continuous_diff.measurable MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, cube_mass ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), sq]

theorem window_pos (ha : 0 < a) : 0 < (window a).real univ := by
  rw [window_mass ha.le]
  positivity

theorem cube_ae (a : ℝ) : ∀ᵐ x ∂cube a, ‖x‖ ≤ a := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Weight 7)))
    (measurableSet_closedBall (x := 0) (ε := a))] with x hx
  simpa [mem_closedBall] using hx

theorem window_dom (a : ℝ) : window a ≤ (cube a univ) • cube (2*a) := by
  refine Measure.le_iff.mpr (fun S hs => ?_)
  rw [window, Measure.map_apply continuous_diff.measurable hs, Measure.prod_apply
    (continuous_diff.measurable hs), smul_apply, smul_eq_mul]
  refine le_trans (b := ∫⁻ _x, cube (2*a) S ∂cube a) (lintegral_mono_ae ?_)
    (by rw [lintegral_const, mul_comm])
  filter_upwards [cube_ae a] with x hx
  rw [cube, cube, Measure.restrict_apply ((measurable_prodMk_left) (continuous_diff.measurable hs)),
    Measure.restrict_apply hs]
  have hp := ((volume : Measure (Weight 7)).measurePreserving_sub_left x).measure_preimage
    (hs.inter (measurableSet_closedBall (x := 0) (ε := 2*a))).nullMeasurableSet
  refine le_trans (measure_mono ?_) hp.le
  intro y hy
  refine ⟨hy.1, ?_⟩
  have hy' : ‖y‖ ≤ a := by simpa [mem_closedBall] using hy.2
  rw [mem_closedBall, dist_zero_right]
  exact (norm_sub_le x y).trans (by linarith)

theorem window_ae (a : ℝ) : ∀ᵐ x ∂window a, ‖x‖ ≤ 2*a := by
  apply (ae_mono (window_dom a))
  exact (cube_ae (2*a)).filter_mono (Measure.ae_smul_measure_le _)

end KLP.Energy
