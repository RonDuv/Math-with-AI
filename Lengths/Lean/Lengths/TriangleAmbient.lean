import Lengths.TriangleInputs
import Lengths.CalibMetric

/-! Discharge the abstract ambient geometry input using the verified jet radius. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
namespace Lengths.Hyp.Triangle
open scoped Curv.Cached
open Curv (Field pullback jet)

theorem jet_sub {g h : Field} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (x : V) :
    jet (g - h) x = jet g x - jet h x := by
  have hd : fderiv ℝ (g - h) = fderiv ℝ g - fderiv ℝ h := by
    funext p
    exact fderiv_sub (Curv.diffAt_of_smooth hg.contDiffAt) (Curv.diffAt_of_smooth hh.contDiffAt)
  have hdd : fderiv ℝ (fderiv ℝ (g - h)) x =
      fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ h) x := by
    rw [hd]
    exact fderiv_sub (Curv.diffAt_of_smooth (Curv.smoothAt_deriv hg.contDiffAt))
      (Curv.diffAt_of_smooth (Curv.smoothAt_deriv hh.contDiffAt))
  exact Prod.ext rfl (Prod.ext (congrFun hd x) hdd)

theorem ambientSupply : AmbientSupply := by
  obtain ⟨ε, he, hgood⟩ := Calib.admissible_radius
  refine ⟨ε, he, ?_⟩
  intro g hg hs hsmall
  apply Calib.geometry hg hs
  intro F
  apply hgood
  have hj := hsmall F
  rwa [pullback_sub, Frame.pullback_base,
    jet_sub (Curv.smooth_pullback hg F.smooth) base_metric.smooth] at hj

end Lengths.Hyp.Triangle
