import KLP.Exterior.MinorBounds

/-! Relative projective variation and the complementary polynomial chart bound. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

theorem distLine_sub_le {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    distLine x y ≤ 2 * len (x-y) * len y := by
  have he : distLine x y = distLine (x-y) y := by
    unfold distLine
    congr 1
    funext ⟨i,j⟩
    rw [wedge_apply,wedge_apply,Pi.sub_apply,Pi.sub_apply]
    ring
  rw [he, ← sq_le_sq₀ (distLine_nonneg _ _)
    (mul_nonneg (mul_nonneg zero_le_two (len_nonneg _)) (len_nonneg _)),distLine_sq]
  nlinarith [sq_nonneg ((x-y) ⬝ᵥ y),sq_nonneg (len (x-y)*len y)]

theorem frame_dist_sub_le (g h : G 7) (i : Index) (x : K) (hg : 0 ≤ sigma g x i) :
    distLine (frame i (act g x)) (frame i (act h x)) ≤
      2 * len (extMat i g *ᵥ frame i x - extMat i h *ᵥ frame i x) := by
  have hd := distLine_sub_le (extMat i g *ᵥ frame i x) (extMat i h *ᵥ frame i x)
  conv_lhs at hd =>
    rw [extMat_frame, extMat_frame, distLine_smul, abs_of_pos
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)), mul_assoc]
  rw [len_frame_action] at hd
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (sigma h x i))).mp
  rw [mul_comm (Real.exp (sigma h x i)) (2 * _)]
  exact (le_mul_of_one_le_left (mul_nonneg (Real.exp_pos _).le (distLine_nonneg _ _))
    (Real.one_le_exp_iff.mpr hg)).trans hd

theorem uni_entry_bound (v : NCoords 7) {R : ℝ} (hR : 1 ≤ R) (hv : ‖v‖ ≤ R)
    (i j : Fin 7) : |(unipotent v).val i j| ≤ R := by
  rcases lt_trichotomy i j with h|h|h
  · let r : Root 7 := ⟨(i,j),h⟩
    exact (congrArg abs (root_entry v r)).le.trans ((norm_le_pi_norm v r).trans hv)
  · subst j
    rw [unipotent_diag,abs_one]
    exact hR
  · rw [(mem_parabolic _).mp (unipotent v).property.1 _ _ h, abs_zero]
    exact zero_le_one.trans hR

theorem uni_entry_diff (v z : NCoords 7) (i j : Fin 7) :
    |(unipotent v).val i j - (unipotent z).val i j| ≤ ‖v-z‖ := by
  rcases lt_trichotomy i j with h|h|h
  · let r : Root 7 := ⟨(i,j),h⟩
    change |(unipotent v).val (row (rootIdx r)) r.val.2 -
      (unipotent z).val (row (rootIdx r)) r.val.2| ≤ _
    rw [root_entry,root_entry]
    exact norm_le_pi_norm (v-z) r
  · subst j
    rw [unipotent_diag,unipotent_diag,sub_self,abs_zero]
    exact norm_nonneg _
  · rw [(mem_parabolic _).mp (unipotent v).property.1 _ _ h,
      (mem_parabolic _).mp (unipotent z).property.1 _ _ h,sub_self,abs_zero]
    exact norm_nonneg _

def chartConst := ∑ i : Index, 2 * colConst i

theorem chartConst_nonneg : 0 ≤ chartConst :=
  Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (colConst_nonneg _)

theorem lower_lipschitz (v z : NCoords 7) {R : ℝ} (hR : 1 ≤ R)
    (hv : ‖v‖ ≤ R) (hz : ‖z‖ ≤ R) :
    flagDist (act (lower v) 1) (act (lower z) 1) ≤ chartConst * R^5 * ‖v-z‖ := by
  rw [chartConst, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (frame_dist_sub_le _ _ i _ (lower_expansion v i)).trans ?_
  have h := first_col_sub_le (g := lower v) (h := lower z) hR (norm_nonneg (v-z))
    (fun i j => uni_entry_bound v hR hv j i) (fun i j => uni_entry_bound z hR hz j i)
    (fun i j => uni_entry_diff v z j i) i
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring)

theorem chart_lipschitz (x : K) (v z : NCoords 7) {R : ℝ} (hR : 1 ≤ R)
    (hv : ‖v‖ ≤ R) (hz : ‖z‖ ≤ R) :
    flagDist (chart x v) (chart x z) ≤ chartConst * R^5 * ‖v-z‖ := by
  rw [chart,chart,flagDist_mul_left,opposite_act,opposite_act,flagDist_mul_left,
    ← mirror_norm (v-z)]
  exact lower_lipschitz _ _ hR ((mirror_norm v).le.trans hv) ((mirror_norm z).le.trans hz)

end KLP.Exterior
