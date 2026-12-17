import KLP.Moving.Coordinates
import KLP.Sampling.Region

/-! One logarithmic allowance b controls the fixed chart and all
polynomial losses in the triangular coordinates. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

structure Large (b : ℝ) : Prop where
  ten : 10 ≤ b
  size : sizeCost ≤ b
  rate : ratioRate 1 ≤ Real.exp b

variable {b a c x y : ℝ}

theorem exp_product (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp c) (hy' : 0 ≤ y) :
    x*y ≤ Real.exp (a+c) := by
  rw [Real.exp_add]
  exact mul_le_mul hx hy hy' (Real.exp_pos _).le

namespace Large
variable (hb : Large b)
include hb

theorem pos : 0 < b := by linarith [hb.ten]

theorem seven : 7 ≤ Real.exp b := by linarith [hb.ten, Real.add_one_le_exp b]

theorem two : 2 ≤ Real.exp b := by linarith [hb.seven]

theorem fortyNine : 49 ≤ Real.exp (2*b) := by
  rw [two_mul, Real.exp_add]
  nlinarith [hb.seven]

theorem sum_le (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp a) :
    x + y ≤ Real.exp (a+b) := by
  rw [Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left hb.two (Real.exp_pos a).le]

theorem weight_lip {r : ℝ} (hr : 0 ≤ r) {x y : G 7}
    (hx : Kernel.size x ≤ Real.exp r) (hy : Kernel.size y⁻¹ ≤ Real.exp r) :
    ‖weight (pPart x) - weight (pPart y)‖ ≤ Real.exp (b+11*r) * ‖flat x - flat y‖ := by
  refine (weight_ratio (Real.one_le_exp_iff.mpr hr) hx hy).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have he : Real.exp (11*r) = Real.exp r ^ 11 := by
    simpa using Real.exp_nat_mul r 11
  rw [Real.exp_add, he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb.rate (by positivity))
  unfold ratioRate profileRate
  ring

theorem upper_region {g : G 7} {k : K} (hd : dOut g k ≤ b)
    {v : positive 7} (hv : v ∈ pRegion b) : upper g k * v ∈ pRegion (8*b) := by
  have ha := size_nAfter (outputP g k)
  rw [output_defect] at ha
  have hu := kappa_of_size hb.pos.le (ha.trans (Real.exp_le_exp.mpr hd))
  change ‖kappa ((upper g k).val * v.val)‖ ≤ _
  refine (kappa_subadd _ _).trans ?_
  have h := hb.size
  change ‖kappa (upper g k).val‖ ≤ _ at hu
  change ‖kappa v.val‖ ≤ b at hv
  linarith

end Large
end KLP.Moving
