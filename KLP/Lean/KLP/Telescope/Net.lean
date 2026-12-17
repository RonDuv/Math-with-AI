import KLP.Telescope.Difference

/-! A fixed finite partition of the annulus in the six scaled coordinates. -/
open KLP.Haar KLP.Prefix KLP.Kernel Set Metric
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

theorem annulus_compact (D : ℝ) : IsCompact (annulus D) := by
  refine (isCompact_closedBall (0:Weight 7) (3*D)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) ?_
  exact fun x h => mem_closedBall.mpr (by rw [dist_zero_right]; exact h.2)

theorem max_index (x : Weight 7) : ∃ i : Dir, |x i| = ‖x‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  exact ⟨i, le_antisymm (norm_le_pi_norm _ _)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg (x i))).mpr fun j => hi j (Finset.mem_univ j))⟩

structure Net (D δ : ℝ) where
  pos : 0 < δ
  Q : Finset (Weight 7)
  within : ∀ q ∈ Q, q ∈ annulus D
  covers : ∀ x ∈ annulus D, ∃ q ∈ Q, ‖x-q‖ ≤ δ/2

theorem exists_net (D : ℝ) {δ : ℝ} (hδ : 0 < δ) : Nonempty (Net D δ) := by
  obtain ⟨Q,hQ,hf,hc⟩ := (annulus_compact D).finite_cover_balls (half_pos hδ)
  refine ⟨⟨hδ,hf.toFinset, fun _ h => hQ (hf.mem_toFinset.mp h),?_⟩⟩
  intro x hx
  obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hc hx)
  exact ⟨q,hf.mem_toFinset.mpr hq, (dist_eq_norm x q) ▸ (mem_ball.mp hxq).le⟩

variable {D δ : ℝ}

def hat (δ : ℝ) (q x : Weight 7) := radial (δ/2) (x-q)

theorem hat_unit (δ : ℝ) (q x : Weight 7) : hat δ q x ∈ Icc (0:ℝ) 1 :=
  radial_unit _ _

theorem hat_continuous (δ : ℝ) (q : Weight 7) : Continuous (hat δ q) :=
  (continuous_radial _).comp (continuous_id.sub continuous_const)

theorem hat_lip (hδ : 0 < δ) (q x y : Weight 7) :
    |hat δ q x - hat δ q y| ≤ (δ/2)⁻¹ * ‖x-y‖ := by
  refine (mask_diff _ _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos (half_pos hδ),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

namespace Net
variable (N : Net D δ)

def denom (x : Weight 7) := max 1 (∑ q ∈ N.Q, hat δ q x)

def coeff (q x : Weight 7) := hat δ q x / N.denom x

def lipCost := (1 + (N.Q.card : ℝ)) * (δ/2)⁻¹

theorem lipCost_nonneg : 0 ≤ N.lipCost := by
  have h := N.pos
  unfold lipCost
  positivity

theorem denom_one (x : Weight 7) : 1 ≤ N.denom x := le_max_left ..

theorem denom_pos (x : Weight 7) : 0 < N.denom x := zero_lt_one.trans_le (N.denom_one x)

theorem coeff_unit (q x : Weight 7) : N.coeff q x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (hat_unit _ _ _).1 (N.denom_pos x).le,
    (div_le_one (N.denom_pos x)).mpr ((hat_unit _ _ _).2.trans (N.denom_one _))⟩

theorem continuous_coeff (q : Weight 7) : Continuous (N.coeff q) := by
  have hc : Continuous N.denom :=
    continuous_const.max (continuous_finsetSum _ fun p _ => hat_continuous _ p)
  exact (hat_continuous _ _).div hc (fun x => (N.denom_pos x).ne')

theorem coeff_support {q x : Weight 7} (h : N.coeff q x ≠ 0) : ‖x-q‖ ≤ δ := by
  by_contra! hq
  have he : hat δ q x = 0 := radial_zero (half_pos N.pos) (by linarith)
  exact h (by rw [coeff,he,zero_div])

theorem coeff_sum {x : Weight 7} (h : x ∈ annulus D) : ∑ q ∈ N.Q, N.coeff q x = 1 := by
  obtain ⟨q,hq,hx⟩ := N.covers x h
  have hs : 1 ≤ ∑ r ∈ N.Q, hat δ r x := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun r => hat δ r x)
      (fun r _ => (hat_unit _ _ _).1) hq)
    exact (radial_one (half_pos N.pos) hx).ge
  simp only [coeff,← Finset.sum_div,denom,max_eq_right hs,div_self
    (zero_lt_one.trans_le hs).ne']

theorem denom_lip (x y : Weight 7) :
    |N.denom x - N.denom y| ≤ (N.Q.card:ℝ) * ((δ/2)⁻¹ * ‖x-y‖) := by
  have hδ := N.pos
  unfold denom
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    positivity
  rw [← Finset.sum_sub_distrib,← nsmul_eq_mul,← Finset.sum_const]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => hat_lip hδ _ _ _)

theorem denom_mul (q x : Weight 7) : N.denom x * N.coeff q x = hat δ q x :=
  mul_div_cancel₀ _ (N.denom_pos _).ne'

theorem coeff_lip (q x y : Weight 7) :
    |N.coeff q x - N.coeff q y| ≤ N.lipCost * ‖x-y‖ := by
  have ht : N.denom x * (N.coeff q x - N.coeff q y) =
      hat δ q x - hat δ q y + (N.denom y - N.denom x) * N.coeff q y := by
    rw [mul_sub,sub_mul,N.denom_mul,N.denom_mul]
    ring
  have hv : |N.coeff q y| ≤ 1 :=
    (abs_of_nonneg (N.coeff_unit q y).1).trans_le (N.coeff_unit q y).2
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _) (N.denom_one x)) ?_
  rw [← abs_of_pos (N.denom_pos x), ← abs_mul, ht]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_sub_comm (N.denom y)]
  refine (add_le_add (hat_lip N.pos q x y) ((mul_le_of_le_one_right (abs_nonneg _) hv).trans
    (N.denom_lip x y))).trans_eq ?_
  rw [lipCost]
  ring

end Net
end KLP.Telescope
