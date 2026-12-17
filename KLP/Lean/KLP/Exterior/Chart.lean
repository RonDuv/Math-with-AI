import KLP.Exterior.Local

/-! Recover opposite-cell coordinates from the leading and one displaced minor. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

def rootIdx (r : Root 7) : Index :=
  ⟨r.val.1.val, by have h := r.property; omega⟩

theorem row_rootIdx (r : Root 7) : row (rootIdx r) = r.val.1 := rfl

theorem root_le (r : Root 7) : row (rootIdx r) ≤ r.val.2 := r.property.le

theorem root_entry (v : NCoords 7) (r : Root 7) :
    (unipotent v).val (row (rootIdx r)) r.val.2 = v r :=
  congrFun (entries_unipotent v) r

theorem lower_col (v : NCoords 7) (r : Root 7) :
    (extMat (rootIdx r) (lower v) *ᵥ frame (rootIdx r) 1)
      (replaceFace (rootIdx r) r.val.2 (root_le r)) = v r := by
  rw [frame_one,Matrix.mulVec_single_one]
  exact (lower_minor v (rootIdx r) r.val.2 (root_le r)).trans (root_entry v r)

theorem lower_col_front (v : NCoords 7) (i : Index) :
    (extMat i (lower v) *ᵥ frame i 1) (front i) = 1 := by
  rw [frame_one,Matrix.mulVec_single_one]
  exact lower_front v i

theorem abs_entry_lower (v : NCoords 7) (r : Root 7) :
    |v r| ≤ Real.exp (sigma (lower v) 1 (rootIdx r)) := by
  have h := abs_le_len (extMat (rootIdx r) (lower v) *ᵥ frame (rootIdx r) 1)
    (replaceFace (rootIdx r) r.val.2 (root_le r))
  rw [lower_col, len_frame_action] at h
  exact h

theorem abs_sub_lower (v z : NCoords 7) (r : Root 7) :
    |v r - z r| ≤
      Real.exp (sigma (lower v) 1 (rootIdx r) + sigma (lower z) 1 (rootIdx r)) *
        flagDist (act (lower v) 1) (act (lower z) 1) := by
  let i := rootIdx r
  let j := replaceFace i r.val.2 (root_le r)
  let x (u : NCoords 7) : Vec i := extMat i (lower u) *ᵥ frame i 1
  have h : |wedge (x v) (x z) (j,front i)| ≤ distLine (x v) (x z) :=
    abs_le_len _ _
  rw [wedge_apply, show x v j = _ from lower_col v r, show x z j = _ from lower_col z r,
    show x v (front i) = _ from lower_col_front v i,
    show x z (front i) = _ from lower_col_front z i, mul_one,mul_one] at h
  dsimp only [x] at h
  rw [extMat_frame,extMat_frame,distLine_smul,← Real.exp_add,
    abs_of_pos (Real.exp_pos _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (distLine_le_flagDist _ _ i) (Real.exp_pos _).le)

theorem lower_control {v z : NCoords 7} {b c : ℝ}
    (hv : ∀ i, sigma (lower v) 1 i ≤ b)
    (hz : ∀ i, sigma (lower z) 1 i ≤ c) :
    ‖v - z‖ ≤ Real.exp (b+c) * flagDist (act (lower v) 1) (act (lower z) 1) := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (flagDist_nonneg _ _))).mpr fun r => ?_
  rw [Real.norm_eq_abs,Pi.sub_apply]
  exact (abs_sub_lower v z r).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (add_le_add (hv _) (hz _))) (flagDist_nonneg _ _))

theorem mirror_norm (v : NCoords 7) : ‖mirror v‖ = ‖v‖ := by
  have h (z : NCoords 7) : ‖mirror z‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun r => norm_le_pi_norm _ (mirrorRoot r)
  exact le_antisymm (h v) ((congrArg norm (mirror_involutive v)).symm.le.trans (h _))

theorem chart_inverse_lipschitz (x : K) {v z : NCoords 7} {b c : ℝ}
    (hv : ∀ i, sigma (unipotent v).val reversal i ≤ b)
    (hz : ∀ i, sigma (unipotent z).val reversal i ≤ c) :
    ‖v - z‖ ≤ Real.exp (b+c) * flagDist (chart x v) (chart x z) := by
  rw [opposite_sigma] at hv hz
  rw [← mirror_norm (v - z),chart,chart,flagDist_mul_left,opposite_act,opposite_act,
    flagDist_mul_left]
  exact lower_control hv hz

theorem inverseCoord_le (g : G 7) (x : K) {b : ℝ}
    (hb : ∀ i, kappa g i - sigma g x i ≤ b) :
    ‖inverseCoord g x‖ ≤ Real.exp b := by
  rw [← mirror_norm (inverseCoord g x)]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun r => ?_
  rw [Real.norm_eq_abs]
  refine (abs_entry_lower _ _).trans (Real.exp_le_exp.mpr ?_)
  rw [← opposite_sigma]
  exact (opposite_le_defect _ _ _).trans (hb _)

theorem directCoord_le (g : G 7) (x : K) {b : ℝ}
    (hb : ∀ i, kappa g i - sigma g x i ≤ b) :
    ‖nAfter (cocycle g x)‖ ≤ Real.exp b := by
  have hp : kappa (cocycle g x).val = kappa g := by
    rw [← kappa_mul_left (act g x), act_factor,kappa_mul_right]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun r => ?_
  have h := nAfter_entry_le (cocycle g x) (rootIdx r) r.val.2 (root_le r)
  rw [hp, root_entry] at h
  rw [Real.norm_eq_abs]
  exact h.trans (Real.exp_le_exp.mpr (hb _))

end KLP.Exterior
