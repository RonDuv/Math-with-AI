import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Multiplication of L² functions by continuous functions on a compact space,
as a continuous bilinear map. -/

open Set MeasureTheory Topology
open scoped ENNReal ComplexInnerProductSpace

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X)

private theorem multLp (a : C(X, ℂ)) (f : Lp ℂ 2 μ) :
    MemLp (fun x => a x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (c := ‖a‖)
    (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun x => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)))

private def multVec (a : C(X, ℂ)) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (multLp μ a f).toLp _

private theorem multVec_ae (a : C(X, ℂ)) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, multVec μ a f x = a x * f x := (multLp μ a f).coeFn_toLp

private def multLinear (a : C(X, ℂ)) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := multVec μ a
  map_add' f g := by
    apply Lp.ext
    filter_upwards [multVec_ae μ a (f + g), multVec_ae μ a f, multVec_ae μ a g,
      Lp.coeFn_add f g, Lp.coeFn_add (multVec μ a f) (multVec μ a g)] with x h1 h2 h3 h4 h5
    simp only [h1, h4, h5, Pi.add_apply, h2, h3, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [multVec_ae μ a (c • f), multVec_ae μ a f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (multVec μ a f)] with x h1 h2 h3 h4
    simp only [h1, h3, h4, Pi.smul_apply, h2, smul_eq_mul, RingHom.id_apply, mul_left_comm]

private theorem multLinear_bound (a : C(X, ℂ)) (f : Lp ℂ 2 μ) :
    ‖multLinear μ a f‖ ≤ ‖a‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multVec_ae μ a f] with x hx
  exact (congrArg norm hx).trans_le ((norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)))

private def multFixed (a : C(X, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (multLinear μ a).mkContinuous ‖a‖ (multLinear_bound μ a)

private def multFirst : C(X, ℂ) →ₗ[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ where
  toFun := multFixed μ
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro f
    change multVec μ (a + b) f = multVec μ a f + multVec μ b f
    apply Lp.ext
    filter_upwards [multVec_ae μ (a + b) f, multVec_ae μ a f, multVec_ae μ b f,
      Lp.coeFn_add (multVec μ a f) (multVec μ b f)] with x h1 h2 h3 h4
    simp only [h1, h4, Pi.add_apply, h2, h3, ContinuousMap.add_apply, add_mul]
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro f
    change multVec μ (c • a) f = c • multVec μ a f
    apply Lp.ext
    filter_upwards [multVec_ae μ (c • a) f, multVec_ae μ a f,
      Lp.coeFn_smul c (multVec μ a f)] with x h1 h2 h3
    simp only [h1, h3, Pi.smul_apply, h2, smul_eq_mul, ContinuousMap.smul_apply, mul_assoc]

def multiplier : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (multFirst μ).mkContinuous 1 (fun a => by
    rw [one_mul]
    exact (multFixed μ a).opNorm_le_bound (norm_nonneg _) (multLinear_bound μ a))

theorem multiplier_ae (a : C(X, ℂ)) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, multiplier μ a f x = a x * f x := multVec_ae μ a f

theorem multiplier_bound (a : C(X, ℂ)) (f : Lp ℂ 2 μ) :
    ‖multiplier μ a f‖ ≤ ‖a‖ * ‖f‖ := multLinear_bound μ a f

theorem multiplier_norm_le (a : C(X, ℂ)) : ‖multiplier μ a‖ ≤ ‖a‖ :=
  (multiplier μ a).opNorm_le_bound (norm_nonneg _) (multiplier_bound μ a)

theorem multiplier_asL2 [IsFiniteMeasure μ] (a f : C(X, ℂ)) :
    multiplier μ a (ContinuousMap.toLp 2 μ ℂ f) = ContinuousMap.toLp 2 μ ℂ (a * f) := by
  apply Lp.ext
  filter_upwards [multiplier_ae μ a (ContinuousMap.toLp 2 μ ℂ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (a * f)] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

end KLP.Haar
