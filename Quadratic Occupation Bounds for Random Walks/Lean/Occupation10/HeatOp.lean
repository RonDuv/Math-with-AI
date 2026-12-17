import Occupation10.Elementary
import Occupation10.HeatMass

/-! Finite piece of the walk and a lazy clock. -/
set_option autoImplicit false
open scoped Classical ENNReal InnerProductSpace
noncomputable section

namespace Occupation10.Heat
variable {G : Type} [Group G] {μ : G → ℝ≥0∞} {F : Finset G}

def Q (μ : G → ℝ≥0∞) (F : Finset G) (v : G →₀ ℝ) : G →₀ ℝ :=
  ∑ s ∈ F, (μ s).toReal • rho s v

def P (μ : G → ℝ≥0∞) (F : Finset G) (v : G →₀ ℝ) : G →₀ ℝ :=
  (1 / 2 : ℝ) • (v + Q μ F v)

theorem wt_finite (hl : Law μ) (x : G) : μ x ≠ ⊤ :=
  (ENNReal.lt_top_of_tsum_ne_top (show ∑' s, μ s ≠ ⊤ by rw [hl.1]; exact ENNReal.one_ne_top) x).ne

theorem wt_total (hl : Law μ) (F : Finset G) : (∑ s ∈ F, (μ s).toReal) ≤ 1 := by
  have h : ∑ s ∈ F, μ s ≤ 1 := hl.1 ▸ sum_le_tsum F
  rw [← ENNReal.toReal_sum (fun s _ => wt_finite hl s)]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

omit [Group G] in
theorem inner_pos {f g : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ ⟪f,g⟫_ℝ := by
  rw [inner_count]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hf x) (hg x)

theorem Q_pos {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) (x : G) : 0 ≤ Q μ F v x := by
  simp only [Q, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, rho_apply]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hv _)

theorem P_pos {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) (x : G) : 0 ≤ P μ F v x := by
  simp only [P, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
  exact mul_nonneg (by norm_num) (add_nonneg (hv x) (Q_pos hv x))

theorem Qn_pos {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) (n : ℕ) :
    ∀ x, 0 ≤ (Q μ F)^[n] v x := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Q_pos ih

theorem Pn_pos {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) (n : ℕ) :
    ∀ x, 0 ≤ (P μ F)^[n] v x := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact P_pos ih

theorem Q_norm (hl : Law μ) (F : Finset G) (v : G →₀ ℝ) : ‖Q μ F v‖ ≤ ‖v‖ := by
  unfold Q
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    LinearIsometryEquiv.norm_map, ← Finset.sum_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (wt_total hl F)

theorem P_norm (hl : Law μ) (F : Finset G) (v : G →₀ ℝ) : ‖P μ F v‖ ≤ ‖v‖ := by
  rw [P, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  linarith [Q_norm hl F v, norm_add_le v (Q μ F v)]

theorem Pn_norm (hl : Law μ) (F : Finset G) (v : G →₀ ℝ) (n : ℕ) :
    ‖(P μ F)^[n] v‖ ≤ ‖v‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (P_norm hl F _).trans ih

theorem P_total (hl : Law μ) (F : Finset G) {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) :
    total (P μ F v) ≤ total v := by
  simp only [P, Q, total_smul, total_add, total_sum, total_rho, ← Finset.sum_mul]
  linarith [mul_le_of_le_one_left (total_nonneg hv) (wt_total hl F)]

theorem Pn_total (hl : Law μ) (F : Finset G) {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) (n : ℕ) :
    total ((P μ F)^[n] v) ≤ total v := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (P_total hl F (Pn_pos hv n)).trans ih

theorem Q_adj (hl : Law μ) (hF : ∀ s ∈ F, s⁻¹ ∈ F) (v w : G →₀ ℝ) :
    ⟪Q μ F v,w⟫_ℝ = ⟪v,Q μ F w⟫_ℝ := by
  simp only [Q, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) hF hF
    (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
  intro s _
  rw [hl.2.1 s, (rho s).inner_map_eq_flip, map_inv]
  rfl

theorem P_adj (hl : Law μ) (hF : ∀ s ∈ F, s⁻¹ ∈ F) (v w : G →₀ ℝ) :
    ⟪P μ F v,w⟫_ℝ = ⟪v,P μ F w⟫_ℝ := by
  rw [P, P, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, Q_adj hl hF]

theorem Pn_adj (hl : Law μ) (hF : ∀ s ∈ F, s⁻¹ ∈ F) (n : ℕ) (v w : G →₀ ℝ) :
    ⟪(P μ F)^[n] v,w⟫_ℝ = ⟪v,(P μ F)^[n] w⟫_ℝ := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, P_adj hl hF, ih]

/-- Control of the weighted generator differences by the loss of squared norm. -/
theorem weighted_drop (hl : Law μ) (F : Finset G) (v : G →₀ ℝ) :
    (∑ s ∈ F, (μ s).toReal * ‖rho s v - v‖^2) ≤ 4 * (‖v‖^2 - ‖P μ F v‖^2) := by
  have eq : (∑ s ∈ F, (μ s).toReal * ‖rho s v - v‖^2) =
      (∑ s ∈ F, (μ s).toReal) * (2 * ‖v‖^2) - 2 * ⟪Q μ F v,v⟫_ℝ := by
    simp only [Q, sum_inner, real_inner_smul_left, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map]
    ring
  have hn := pow_le_pow_left₀ (norm_nonneg _) (Q_norm hl F v) 2
  have hw := mul_le_of_le_one_left (show 0 ≤ 2 * ‖v‖^2 by positivity) (wt_total hl F)
  rw [eq, P, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    mul_pow, norm_add_sq_real, real_inner_comm v (Q μ F v)]
  linarith

end Occupation10.Heat
