import KLP.Shell.Law
import KLP.Haar.Diagonal
import Mathlib.Tactic.FinCases

/-! A symmetric regular window. The six fundamental weights are logarithmic
prefixes, so the diagonal ray below has all gaps equal to R. -/
open Set Topology Filter KLP.Haar
open scoped Pointwise QuotientGroup KLP.Haar.Borel ENNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

def center (R : ℝ) : Weight 7 := fun i =>
  (((i.val:ℝ)+1) * (6 - (i.val:ℝ))/2) * R

@[simp] theorem center_rev (R : ℝ) (i : Fin (7 - 1)) : center R i.rev = center R i := by
  have hi : i.val + 1 ≤ 7 - 1 := i.isLt
  simp only [center, Fin.val_rev, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
  congr 1
  norm_num
  ring

theorem center_height (R : ℝ) (i : Fin 7) :
    height (center R) i = (3 - (i.val:ℝ)) * R := by
  fin_cases i <;> norm_num [height, extendWeight, center] <;> ring

theorem center_gap (R : ℝ) (i j : Fin 7) (hij : i < j) (hR : 0 ≤ R) :
    R ≤ height (center R) i - height (center R) j := by
  rw [center_height, center_height, ← sub_mul]
  have hij' : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  exact le_mul_of_one_le_left hR (by linarith)

theorem center_descending {R : ℝ} (hR : 0 ≤ R) :
    Antitone (height (center R)) := by
  intro i j hij
  rcases hij.eq_or_lt with h|h
  · exact h ▸ le_rfl
  · exact sub_nonneg.mp (hR.trans (center_gap R i j h hR))

/-- Properties of an ambient gauge used to construct the law. -/
structure Gauge (κ : G 7 → Weight 7) : Prop where
  cont : Continuous κ
  inv : ∀ g i, κ g⁻¹ i = κ g i.rev
  mul_le : ∀ g h i, κ (g*h) i ≤ κ g i + κ h i
  entry : ∀ g : G 7, ∀ i j : Fin 7, |g i j| ≤ Real.exp (κ g 0)
  diag : ∃ C : ℝ, ∀ t : Weight 7, Antitone (height t) → ‖κ (a t).val - t‖ ≤ C

variable {κ : G 7 → Weight 7}

theorem Gauge.inv_norm (h : Gauge κ) (g : G 7) : ‖κ g⁻¹‖ = ‖κ g‖ := by
  have hle (x : G 7) : ‖κ x⁻¹‖ ≤ ‖κ x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [h.inv]
    exact norm_le_pi_norm _ _
  exact le_antisymm (hle g) (by simpa only [inv_inv] using hle g⁻¹)

theorem Gauge.delta_inv (h : Gauge κ) (g : G 7) : delta (κ g⁻¹) = delta (κ g) := by
  simp only [delta, h.inv]
  exact congrArg (2 * ·) (Equiv.sum_comp Fin.revPerm (κ g))

theorem Gauge.rad_inv (h : Gauge κ) (g : G 7) (R : ℝ) :
    ‖κ g⁻¹ - center R‖ = ‖κ g - center R‖ := by
  have hle (x : G 7) : ‖κ x⁻¹ - center R‖ ≤ ‖κ x - center R‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa only [Pi.sub_apply, h.inv, center_rev] using
      norm_le_pi_norm (κ x - center R) i.rev
  exact le_antisymm (hle g) (by simpa only [inv_inv] using hle g⁻¹)

theorem Gauge.mul_right (h : Gauge κ) (g x : G 7) :
    ‖κ (g*x) - κ g‖ ≤ ‖κ x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_le_iff]
  have h1 : κ x i ≤ ‖κ x‖ := le_trans (le_abs_self _) (norm_le_pi_norm _ _)
  have h2 : κ x⁻¹ i ≤ ‖κ x‖ := le_trans (le_abs_self _)
    ((norm_le_pi_norm (κ x⁻¹) i).trans_eq (h.inv_norm _))
  have h3 := h.mul_le (g*x) x⁻¹ i
  rw [mul_inv_cancel_right] at h3
  constructor <;> linarith [h.mul_le g x i]

theorem Gauge.mul_left (h : Gauge κ) (g x : G 7) :
    ‖κ (x*g) - κ g‖ ≤ ‖κ x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_le_iff]
  have h1 : κ x i ≤ ‖κ x‖ := le_trans (le_abs_self _) (norm_le_pi_norm _ _)
  have h2 : κ x⁻¹ i ≤ ‖κ x‖ := le_trans (le_abs_self _)
    ((norm_le_pi_norm (κ x⁻¹) i).trans_eq (h.inv_norm _))
  have h3 := h.mul_le x⁻¹ (x*g) i
  rw [inv_mul_cancel_left] at h3
  constructor <;> linarith [h.mul_le x g i]

end KLP.Shell
