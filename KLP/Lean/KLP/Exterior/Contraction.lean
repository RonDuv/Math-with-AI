import KLP.Exterior.Distance

/-! Contraction with the exact singular gap and individual QR defects. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

theorem wedge_diag_le (t : Weight 7) (ht : Antitone (height t)) {s : ℝ}
    (hs : ∀ j l, j < l → s ≤ height t j - height t l) (i : Index) (x y : Vec i) :
    distLine (extMat i (a t).val *ᵥ x) (extMat i (a t).val *ᵥ y) ≤
      Real.exp (2*t i-s) * distLine x y := by
  rw [extMat_a]
  refine distLine_diagonal _ _ _ (Real.exp_pos _).le fun I J hij => ?_
  rw [← Real.exp_add,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  by_cases hi : I = front i
  · have hj : J ≠ front i := hij.symm ∘ (·.trans hi.symm)
    linarith [cost_le i t ht I,cost_gap i t ht hs hj]
  · linarith [cost_le i t ht J,cost_gap i t ht hs hi]

theorem wedge_ext_le (g : G 7) {s : ℝ}
    (hs : ∀ j l, j < l → s ≤ height (kappa g) j - height (kappa g) l)
    (i : Index) (x y : Vec i) :
    distLine (extMat i g *ᵥ x) (extMat i g *ᵥ y) ≤
      Real.exp (2*kappa g i-s) * distLine x y := by
  obtain ⟨ht,k,l,he⟩ := svd g
  conv_lhs => rw [he]
  simp only [extMat_mul,← Matrix.mulVec_mulVec,distLine_orthogonal (extMat_orthogonal i k)]
  exact (wedge_diag_le _ ht hs i _ _).trans_eq
    (congrArg (Real.exp (2*kappa g i-s) * ·) (distLine_orthogonal (extMat_orthogonal i l) x y))

theorem act_distLine_le (g : G 7) {s : ℝ}
    (hs : ∀ j l, j < l → s ≤ height (kappa g) j - height (kappa g) l)
    (i : Index) (k l : K) :
    distLine (frame i (act g k)) (frame i (act g l)) ≤
      Real.exp ((kappa g i - sigma g k i) + (kappa g i - sigma g l i) - s) *
        distLine (frame i k) (frame i l) := by
  have h := wedge_ext_le _ hs i (frame i k) (frame i l)
  rw [extMat_frame,extMat_frame,distLine_smul,← Real.exp_add,
    abs_of_pos (Real.exp_pos _)] at h
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (sigma g k i + sigma g l i))).mp
  rw [← mul_assoc, ← Real.exp_add, show sigma g k i + sigma g l i +
      (kappa g i - sigma g k i + (kappa g i - sigma g l i) - s) = 2*kappa g i-s by ring]
  exact h

theorem act_dist_le (g : G 7) {s : ℝ}
    (hs : ∀ j l, j < l → s ≤ height (kappa g) j - height (kappa g) l)
    (k l : K) {u v : ℝ} (hu : ∀ i, kappa g i - sigma g k i ≤ u)
    (hv : ∀ i, kappa g i - sigma g l i ≤ v) :
    flagDist (act g k) (act g l) ≤ Real.exp (u+v-s) * flagDist k l := by
  unfold flagDist
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (act_distLine_le _ hs i k l).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (sub_le_sub (add_le_add (hu i) (hv i)) le_rfl)) (distLine_nonneg _ _)

theorem defect_le_delta (g : G 7) (k : K) (i : Index) :
    kappa g i - sigma g k i ≤ delta (kappa g - sigma g k) / 2 := by
  rw [delta,mul_comm,mul_div_cancel_right₀ _ (two_ne_zero' ℝ)]
  exact Finset.single_le_sum (f := fun j => kappa g j - sigma g k j)
    (fun j _ => sub_nonneg.mpr (sigma_le_kappa _ _ _)) (Finset.mem_univ i)

theorem act_dist_delta (g : G 7) {s : ℝ}
    (hs : ∀ j l, j < l → s ≤ height (kappa g) j - height (kappa g) l)
    (k l : K) :
    flagDist (act g k) (act g l) ≤
      Real.exp ((delta (kappa g - sigma g k) + delta (kappa g - sigma g l))/2 - s) *
        flagDist k l := by
  rw [add_div]
  exact act_dist_le _ hs _ _ (defect_le_delta g k) (defect_le_delta g l)

theorem act_dist_good (g : G 7) {s : ℝ}
    (hs : ∀ j l, j < l → s ≤ height (kappa g) j - height (kappa g) l)
    {k l : K} (hk : k ∈ good g) (hl : l ∈ good g) :
    flagDist (act g k) (act g l) ≤ 48 * Real.exp (-s) := by
  refine (act_dist_le _ hs k l hk hl).trans ?_
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (flagDist_le k l) (by positivity)).trans_eq (by ring)

theorem act_singular_input {g : G 7} {k l : K}
    (h : g = k.val * (a (kappa g)).val * l.val) :
    act g l⁻¹ = k ∧ sigma g l⁻¹ = kappa g := by
  have he : g * (l⁻¹).val = k.val * (a (kappa g)).val := by
    conv_lhs => rw [h]
    rw [Subgroup.coe_inv,mul_inv_cancel_right]
  rw [act,sigma,cocycle,he,kPart_mul,pPart_mul,weight_a]
  exact ⟨rfl,rfl⟩

theorem act_dist_singular {g : G 7} {s : ℝ}
    (hs : ∀ j l, j < l → s ≤ height (kappa g) j - height (kappa g) l)
    {k l : K} (h : g = k.val * (a (kappa g)).val * l.val)
    {x : K} (hx : x ∈ good g) :
    flagDist (act g x) k ≤ 24 * Real.exp (-s) := by
  obtain ⟨ha,hb⟩ := act_singular_input h
  have he (i : Index) : kappa g i - sigma g l⁻¹ i ≤ 0 := by rw [hb,sub_self]
  rw [← ha]
  refine (act_dist_le _ hs x l⁻¹ hx he).trans ?_
  rw [add_zero,sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (flagDist_le x l⁻¹) (by positivity)).trans_eq (by ring)

end KLP.Exterior
