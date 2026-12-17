import KLP.Haar.LinearN
import KLP.Haar.Spaces
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Change of variables for the two triangular charts. -/

open MeasureTheory Set
open scoped ENNReal KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

theorem affine_preimage {T : NCoords d →ₗ[ℝ] NCoords d} {c : ℝ}
    (hdet : LinearMap.det T = Real.exp (-c)) (b : NCoords d) (A : Set (NCoords d)) :
    volume ((fun y => b + T y) ⁻¹' A) = ENNReal.ofReal (Real.exp c) * volume A := by
  change volume (T ⁻¹' ((b + ·) ⁻¹' A)) = _
  rw [Measure.addHaar_preimage_linearMap volume (hdet.trans_ne (Real.exp_pos _).ne'),
    measure_preimage_add, hdet, Real.exp_neg, inv_inv, abs_of_pos (Real.exp_pos _)]

theorem map_fibres {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {φ : X × Y → X × Y}
    {h : X → X} {c : X → ℝ≥0∞} (hφ : Measurable φ) (hh : MeasurePreserving h μ μ)
    (hc : Measurable c) (hfst : ∀ x y, (φ (x, y)).1 = h x)
    (hsnd : ∀ x (A : Set Y), MeasurableSet A →
      ν ((fun y => (φ (x, y)).2) ⁻¹' A) = c (h x) * ν A) :
    (μ.prod ν).map φ = (μ.prod ν).withDensity (fun z => c z.1) := by
  rw [← prod_withDensity_left hc]
  ext A hA
  have hr : Measurable (fun x => ν (Prod.mk x ⁻¹' A)) := measurable_measure_prodMk_left hA
  rw [Measure.map_apply hφ hA, Measure.prod_apply (hφ hA), Measure.prod_apply hA,
    lintegral_withDensity_eq_lintegral_mul _ hc hr, ← hh.lintegral_comp (hc.mul hr)]
  refine lintegral_congr fun x => ?_
  change ν (Prod.mk x ⁻¹' (φ ⁻¹' A)) = c (h x) * ν (Prod.mk (h x) ⁻¹' A)
  rw [← hsnd x _ (measurable_prodMk_left hA)]
  congr 1
  ext y
  change φ (x, y) ∈ A ↔ (h x, (φ (x,y)).2) ∈ A
  rw [← hfst x y]

theorem map_fibres_const {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {φ : X × Y → X × Y}
    {h : X → X} {c : ℝ≥0∞} (hφ : Measurable φ) (hh : MeasurePreserving h μ μ)
    (hfst : ∀ x y, (φ (x, y)).1 = h x)
    (hsnd : ∀ x (A : Set Y), MeasurableSet A →
      ν ((fun y => (φ (x, y)).2) ⁻¹' A) = c * ν A) :
    (μ.prod ν).map φ = c • μ.prod ν := by
  rw [map_fibres (c := fun _ => c) hφ hh measurable_const hfst hsnd, withDensity_const]

abbrev chartVolume (d : ℕ) :=
  (volume : Measure (Weight d)).prod (volume : Measure (NCoords d))

end KLP.Haar
