import KLP.Shell.Bump

/-! The one-step law in dimension seven. All width ratios are allowed here.
Regularity of its support requires the width ratio to be small. -/
open Set Topology Filter KLP.Haar
open scoped Pointwise QuotientGroup KLP.Haar.Borel ENNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

def window (R L : ℝ) (t : Weight 7) : ℝ :=
  bump (L⁻¹ • (t - center R))

def ψ (κ : G 7 → Weight 7) (R L : ℝ) (g : G 7) : ℝ :=
  (L ^ 6)⁻¹ * Real.exp (-delta (κ g)) * window R L (κ g)

variable {κ : G 7 → Weight 7} {R L : ℝ}

theorem window_pos (hL : 0 < L) (R : ℝ) (t : Weight 7) :
    0 < window R L t ↔ ‖t - center R‖ < L := by
  rw [window, bump_pos, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
    inv_mul_lt_iff₀ hL, mul_one]

theorem window_one (hL : 0 < L) {t : Weight 7} (ht : ‖t - center R‖ ≤ L/2) :
    window R L t = 1 := by
  apply bump_eq_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL, mul_one_div]
  exact ht

theorem ψ_nonneg (κ : G 7 → Weight 7) (R L : ℝ) (g : G 7) : 0 ≤ ψ κ R L g :=
  mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (bump_nonneg _)

theorem ψ_le (κ : G 7 → Weight 7) (R L : ℝ) (g : G 7) :
    ψ κ R L g ≤ (L ^ 6)⁻¹ * Real.exp (-delta (κ g)) :=
  mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.exp_pos _).le) (bump_le_one _)

theorem ψ_pos (κ : G 7 → Weight 7) (R : ℝ) (hL : 0 < L) (g : G 7) :
    0 < ψ κ R L g ↔ ‖κ g - center R‖ < L := by
  have hb : 0 < (L^6)⁻¹ * Real.exp (-delta (κ g)) := by positivity
  rw [ψ, mul_pos_iff_of_pos_left hb, window_pos hL]

theorem Gauge.ψ_inv (h : Gauge κ) (R L : ℝ) (g : G 7) : ψ κ R L g⁻¹ = ψ κ R L g := by
  have he : L⁻¹ • (κ g⁻¹ - center R) = fun i => (L⁻¹ • (κ g - center R)) i.rev := by
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, h.inv, center_rev]
  rw [ψ, ψ, h.delta_inv, window, window, he, bump_rev]

theorem Gauge.continuous_ψ (h : Gauge κ) (R L : ℝ) : Continuous (ψ κ R L) :=
  (continuous_const.mul (((continuous_delta 7).comp h.cont).neg.rexp)).mul
    (smooth_bump.continuous.comp ((h.cont.sub (continuous_const (y := center R))).const_smul (L⁻¹)))

theorem Gauge.compact_upper (h : Gauge κ) (C : ℝ) :
    ∃ K : Set (G 7), IsCompact K ∧ ∀ x, κ x 0 ≤ C → x ∈ K := by
  let H : Set (Matrix (Fin 7) (Fin 7) ℝ) := (Icc (-Real.exp C) (Real.exp C)).matrix
  have hc : IsCompact H := isCompact_Icc.matrix
  refine ⟨_, Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hc, fun x hx => ?_⟩
  exact Set.mem_matrix.mpr (fun i j =>
    abs_le.mp ((h.entry x i j).trans (Real.exp_le_exp.mpr hx)))

theorem Gauge.window_compact (h : Gauge κ) (R : ℝ) (hL : 0 < L) :
    ∃ K : Set (G 7), IsCompact K ∧ ∀ x, 0 < ψ κ R L x → x ∈ K := by
  obtain ⟨K,hK,hh⟩ := h.compact_upper (center R 0 + L)
  refine ⟨K,hK,fun x hx => hh x ?_⟩
  have hl := (ψ_pos κ R hL x).mp hx
  have hr := (norm_le_pi_norm (κ x - center R) 0).trans_lt hl
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hr
  linarith

theorem Gauge.exists_step (h : Gauge κ) (Γ : Subgroup (G 7)) [DiscreteTopology Γ]
    [CompactSpace (G 7 ⧸ Γ)] :
    ∃ L₀ : ℝ, ∀ {R L : ℝ}, 0 ≤ R → L₀ < L → ∃ S, Restricted Γ (ψ κ R L) S := by
  obtain ⟨E,hE,hw⟩ := exists_window Γ
  obtain ⟨C,hC⟩ := h.diag
  obtain ⟨B,hB⟩ := hE.exists_bound_of_continuousOn h.cont.continuousOn
  refine ⟨max 0 (B+C), fun {R L} hR hL => ?_⟩
  have hl := lt_of_le_of_lt (le_max_left _ _) hL
  refine hw _ (h.ψ_inv R L) (h.window_compact R hl)
    ⟨(a (center R)).val, fun y hy => (ψ_pos κ R hl _).mpr ?_⟩
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (κ (a (center R)).val) _) ?_
  exact lt_of_le_of_lt (add_le_add ((h.mul_right _ y).trans (hB y hy))
    (hC _ (center_descending hR))) (lt_of_le_of_lt (le_max_right _ _) hL)

theorem Gauge.eventually_step (h : Gauge κ) (Γ : Subgroup (G 7)) [DiscreteTopology Γ]
    [CompactSpace (G 7 ⧸ Γ)] {c : ℝ} (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, ∃ S, Restricted Γ (ψ κ R (c*R)) S := by
  obtain ⟨L₀,hL⟩ := h.exists_step Γ
  have hlim : Tendsto (fun x : ℝ => c*x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually (eventually_gt_atTop L₀)]
    with R hR hR' using hL hR hR'

end KLP.Shell
