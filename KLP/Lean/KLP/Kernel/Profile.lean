import KLP.Kernel.Size
import KLP.Shell.Shift
import KLP.Exterior.MinorBounds

/-! Local Lipschitz estimates for the singular profile and positive triangular
weights. The constants need no lower bound on a singular-value gap. -/

open KLP.Haar KLP.Shell KLP.Exterior Set Matrix
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

def profileRate (B : ℝ) : ℝ := ‖colConst‖ * (7 * B) ^ 5 * 7

theorem profileRate_nonneg {B : ℝ} (h : 0 ≤ B) : 0 ≤ profileRate B := by
  unfold profileRate
  positivity

theorem exp_kappa_upper {B : ℝ} (hB : 1 ≤ B) {g : G 7} (hg : size g ≤ B)
    (i : Index) : Real.exp (kappa g i) - 1 ≤ profileRate B * inc g := by
  obtain ⟨k, hk⟩ := KLP.Exterior.exists_max g i
  have hkg : size (g * k.val) ≤ 7 * B := by
    refine (size_mul _ _).trans ?_
    exact (mul_le_of_le_one_right (by have := size_nonneg g; positivity)
      (size_rotation k)).trans (by gcongr)
  have h1 : 1 ≤ 7 * B := by linarith
  have hdiff : ‖flat (g * k.val) - flat k.val‖ ≤ 7 * inc g :=
    (left_move _ _).trans
      (mul_le_of_le_one_right (by have := inc_nonneg g; positivity) (size_rotation _))
  have hd := first_col_sub_le (g := g * k.val) (h := k.val) h1
    ((norm_nonneg _).trans hdiff) ((size_le_iff (zero_le_one.trans h1)).mp hkg)
    ((size_le_iff (zero_le_one.trans h1)).mp ((size_rotation k).trans h1))
    ((flat_sub_le_iff ((norm_nonneg _).trans hdiff)).mp hdiff) i
  have he := (abs_sub_len_le _ _).trans hd
  rw [extMat_mul, ← Matrix.mulVec_mulVec, frame_one, Matrix.mulVec_single_one] at he
  change |len (extMat i g *ᵥ frame i k) - len (frame i k)| ≤ _ at he
  rw [len_frame_action, len_frame] at he
  have hc : colConst i ≤ ‖colConst‖ :=
    (le_abs_self _).trans (norm_le_pi_norm _ _)
  rw [hk]
  refine (le_abs_self _).trans (he.trans ?_)
  rw [profileRate, mul_assoc _ 7]
  have := inc_nonneg g
  gcongr

private theorem kappa_upper {B : ℝ} (hB : 1 ≤ B) {g : G 7} (hg : size g ≤ B)
    (i : Index) : kappa g i ≤ profileRate B * inc g := by
  linarith [Real.add_one_le_exp (kappa g i), exp_kappa_upper hB hg i]

theorem kappa_inc {B : ℝ} (hB : 1 ≤ B) {g : G 7} (hg : size g ≤ B) :
    ‖kappa g‖ ≤ profileRate B * inc g := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (profileRate_nonneg (zero_le_one.trans hB)) (inc_nonneg g))).mpr fun i => ?_
  have h0 := sigma_le_kappa (1 : positive 7).val 1 i
  rw [sigma_positive, weight_one, Pi.zero_apply] at h0
  have hx := gauge.mul_le g g⁻¹ i
  rw [mul_inv_cancel, kappa_inv] at hx
  have hz : 0 ≤ kappa 1 i := h0
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [kappa_upper hB hg i.rev], kappa_upper hB hg i⟩

theorem small_kappa {g : G 7} (hg : inc g ≤ 1) :
    ‖kappa g‖ ≤ profileRate 2 * inc g :=
  kappa_inc (by norm_num) (size_le_two hg)

theorem small_weight {p : positive 7} (hp : inc p.val ≤ 1) :
    ‖weight p‖ ≤ profileRate 2 * inc p.val :=
  (sigma_positive p ▸ sigma_bound p.val 1 : ‖weight p‖ ≤ ‖kappa p.val‖).trans (small_kappa hp)

def ratioRate (B : ℝ) := profileRate (7 * B * B) * 7 * B

theorem ratioRate_nonneg {B : ℝ} (h : 0 ≤ B) : 0 ≤ ratioRate B :=
  mul_nonneg (mul_nonneg (profileRate_nonneg (by positivity)) (by norm_num)) h

theorem kappa_ratio {B : ℝ} (hB : 1 ≤ B) {x y : G 7} (hx : size x ≤ B) (hy : size y⁻¹ ≤ B) :
    ‖kappa (x * y⁻¹)‖ ≤ ratioRate B * ‖flat x - flat y‖ := by
  have hB' : 1 ≤ 7 * B * B := by nlinarith
  have hh : size (x * y⁻¹) ≤ 7 * B * B := by
    refine (size_mul _ _).trans ?_
    have := size_nonneg y⁻¹
    gcongr
  refine (kappa_inc hB' hh).trans ?_
  rw [ratioRate, show profileRate (7 * B * B) * 7 * B * ‖flat x - flat y‖ =
      profileRate (7 * B * B) * (7 * ‖flat x - flat y‖ * B) by ring]
  exact mul_le_mul_of_nonneg_left ((inc_mul_inv _ _).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))) (profileRate_nonneg (zero_le_one.trans hB'))

theorem weight_ratio {B : ℝ} (hB : 1 ≤ B) {x y : G 7} (hx : size x ≤ B) (hy : size y⁻¹ ≤ B) :
    ‖weight (pPart x) - weight (pPart y)‖ ≤ ratioRate B * ‖flat x - flat y‖ := by
  have hm := (View.input.weight_move (x * y⁻¹) y).trans (kappa_ratio hB hx hy)
  rwa [inv_mul_cancel_right, View.proj] at hm

theorem profile_ratio {B : ℝ} (hB : 1 ≤ B) {x y : G 7} (hx : size x ≤ B) (hy : size y⁻¹ ≤ B) :
    ‖kappa x - kappa y‖ ≤ ratioRate B * ‖flat x - flat y‖ := by
  have hm := (gauge.mul_left y (x * y⁻¹)).trans (kappa_ratio hB hx hy)
  rwa [inv_mul_cancel_right] at hm

theorem kappa_sandwich (x y g : G 7) :
    ‖kappa (x * g * y⁻¹) - kappa g‖ ≤ ‖kappa x‖ + ‖kappa y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (kappa (x * g)) _).trans ?_
  rw [add_comm]
  exact add_le_add (gauge.mul_left g x) ((gauge.mul_right _ _).trans_eq (gauge.inv_norm y))

theorem profile_sandwich {B : ℝ} (hB : 1 ≤ B)
    {x y x' y' : G 7} (hx : size x ≤ B) (hy : size y ≤ B)
    (hx' : size x'⁻¹ ≤ B) (hy' : size y'⁻¹ ≤ B) (g : G 7) :
    ‖kappa (x * g * y⁻¹) - kappa (x' * g * y'⁻¹)‖ ≤
      ratioRate B * (‖flat x - flat x'‖ + ‖flat y - flat y'‖) := by
  have he := kappa_sandwich (x * x'⁻¹) (y * y'⁻¹) (x' * g * y'⁻¹)
  simp only [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at he
  rw [mul_add]
  exact he.trans (add_le_add (kappa_ratio hB hx hx') (kappa_ratio hB hy hy'))

theorem kappa_move {u v : positive 7} (hu : inc u.val ≤ 1) (hv : inc v.val ≤ 1)
    (p : positive 7) :
    ‖kappa (u * p * v).val - kappa p.val‖ ≤ profileRate 2 * (inc u.val + inc v.val) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_add]
  have he := kappa_sandwich u.val v.val⁻¹ p.val
  rw [inv_inv, gauge.inv_norm] at he
  exact he.trans (add_le_add (small_kappa hu) (small_kappa hv))

theorem weight_move {u v : positive 7} (hu : inc u.val ≤ 1) (hv : inc v.val ≤ 1)
    (p : positive 7) :
    ‖weight (u * p * v) - weight p‖ ≤ profileRate 2 * (inc u.val + inc v.val) := by
  rw [weight_mul, weight_mul, add_right_comm, add_sub_cancel_right, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (small_weight hu) (small_weight hv))

theorem defect_move {u v : positive 7} (hu : inc u.val ≤ 1) (hv : inc v.val ≤ 1)
    (p : positive 7) :
    |defect (u * p * v) - defect p| ≤ 24 * profileRate 2 * (inc u.val + inc v.val) := by
  have hk := (abs_delta_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    (kappa_move hu hv p) (by norm_num))
  have hw := (abs_delta_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    (weight_move hu hv p) (by norm_num))
  rw [defect, defect, abs_sub_le_iff]
  constructor <;> linarith [abs_sub_le_iff.mp hk, abs_sub_le_iff.mp hw]

end KLP.Kernel
