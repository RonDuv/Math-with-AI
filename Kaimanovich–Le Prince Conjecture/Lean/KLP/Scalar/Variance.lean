import KLP.Scalar.Patch

/-! A quantitative Fourier gap from two patches and the mean QR defect. -/
open KLP.Haar KLP.Exterior KLP.Shell
noncomputable section
namespace KLP.Scalar

variable {Γ : Subgroup (G 7)} {R L C : ℝ} {w : Walk Γ R L}

def osc (L : ℝ) (θ : Weight 7) (x : K) (g : G 7) := wave L θ (sigma g x)
def mean (w : Walk Γ R L) (θ : Weight 7) (x : K) := avg w (osc L θ x)

@[simp] theorem osc_norm (L : ℝ) (θ : Weight 7) (x : K) (g : G 7) :
    ‖osc L θ x g‖ = 1 := wave_norm _ _ _

theorem wave_near (hL : 0 < L) (θ b : Weight 7) (x : K) (g : G 7) {D : ℝ}
    (hg : ‖kappa g - b‖ ≤ D) :
    ‖osc L θ x g - wave L θ b‖ ≤ 6 * ‖θ‖ * (D + dIn g x) / L := by
  have hh : ‖sigma g x - b‖ ≤ D + dIn g x := by
    have hm := norm_sub_le_norm_sub_add_norm_sub (sigma g x) (kappa g) b
    rw [norm_sub_rev (sigma g x) (kappa g)] at hm
    rw [add_comm D]
    exact hm.trans (add_le_add (dIn_dist g x) hg)
  exact (wave_lipschitz hL θ (sigma g x) b).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) hL.le)

theorem osc_mean_distance (h : Bounds w C) (hL : 8*C ≤ L) (θ : Weight 7) (x : K) :
    avg w (fun g => ‖osc L θ x g - mean w θ x‖) ≤ 24 * ‖θ‖ := by
  refine (avg_norm_sub_le w (osc L θ x) (wave L θ (center R))).trans ?_
  have ht := avg_mono w (fun g hg => wave_near w.L_pos θ (center R) x g (w.shell g hg).le)
  rw [avg_div,avg_mul,avg_add,avg_const] at ht
  refine (mul_le_mul_of_nonneg_left ht zero_le_two).trans ?_
  have hw := (mean_defect h x).trans hL
  rw [← mul_div_assoc,div_le_iff₀ w.L_pos]
  nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg θ)]

private theorem separated_lower {θ b : Weight 7} {z : ℂ}
    (hb : ‖θ‖/16 ≤ ‖wave L θ b-z‖) (hL : 0 < L) (x : K) (g : G 7)
    (hg : ‖kappa g - b‖ ≤ L/1024) :
    ‖θ‖/32 ≤ ‖osc L θ x g-z‖ + 6 * ‖θ‖ * dIn g x / L := by
  have hn := wave_near hL θ b x g hg
  rw [mul_add,add_div,show 6 * ‖θ‖ * (L/1024) / L = 6*‖θ‖/1024 by field_simp] at hn
  have ht := norm_sub_le_norm_sub_add_norm_sub (wave L θ b) (osc L θ x g) z
  rw [norm_sub_rev (wave L θ b) (osc L θ x g)] at ht
  linarith [norm_nonneg θ]

theorem mean_distance_lower (h : Bounds w C) (hL : 1024*C ≤ L)
    (hl : 48*C/L ≤ patchMass C/64) (θ : Weight 7) (hθ : ‖θ‖ ≤ 1) (x : K) (z : ℂ) :
    patchMass C/64 * ‖θ‖ ≤ avg w (fun g => ‖osc L θ x g-z‖) := by
  obtain ⟨b,hb,hs⟩ := separated_center θ hθ w.L_pos R z
  let F (g : G 7) := ‖osc L θ x g-z‖ + 6 * ‖θ‖ * dIn g x / L
  have hf (g : G 7) : 0 ≤ F g :=
    add_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg (by positivity) (dIn_nonneg _ _)) w.L_pos.le)
  have he : patchMass C * (‖θ‖/32) ≤ avg w F := by
    refine (mul_le_mul_of_nonneg_right (patch_weight h hL b hb) (by positivity)).trans ?_
    rw [Finset.sum_mul,avg_real]
    refine (Finset.sum_le_sum (s := w.patchSet b (L/1024))
      (g := fun g => w.p g * F g) (fun g hg => ?_)).trans ?_
    · exact mul_le_mul_of_nonneg_left
        (separated_lower hs w.L_pos x g (Finset.mem_filter.mp hg).2) (w.p_nonneg _)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun g _ _ => mul_nonneg (w.p_nonneg _) (hf g)
  unfold F at he
  rw [avg_add,avg_div,avg_mul] at he
  have he' : 6 * ‖θ‖ * avg w (fun g => dIn g x) / L ≤ patchMass C/64 * ‖θ‖ := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mean_defect h x) (by positivity : 0 ≤ 6*‖θ‖)) w.L_pos.le).trans ?_
    convert mul_le_mul_of_nonneg_right hl (norm_nonneg θ) using 1
    ring
  linarith

def gap (C : ℝ) : ℝ := min (1/4) ((patchMass C / 64)^2 / 2)

theorem gap_pos (hC : 0 < C) : 0 < gap C := by
  have hm := patchMass_pos hC
  exact lt_min (by norm_num) (by positivity)

theorem gap_small (C : ℝ) : gap C ≤ 1/4 := min_le_left _ _

theorem mean_contraction (h : Bounds w C) (hL : 1024*C ≤ L)
    (hl : 48*C/L ≤ patchMass C/64) (θ : Weight 7) (hθ : ‖θ‖ ≤ 1) (x : K) :
    ‖mean w θ x‖ ≤ 1 - gap C * ‖θ‖ ^ 2 := by
  have hp := patchMass_pos h.pos
  have hd := pow_le_pow_left₀ (by positivity : 0 ≤ patchMass C/64 * ‖θ‖)
    (mean_distance_lower h hL hl θ hθ x (mean w θ x)) 2
  have hv := hd.trans (avg_unit_variance w (osc L θ x) (osc_norm L θ x))
  rw [mul_pow] at hv
  change _ ≤ 1 - ‖mean w θ x‖ ^ 2 at hv
  have hg := mul_le_mul_of_nonneg_right (show gap C ≤ (patchMass C/64)^2/2 from min_le_right _ _)
    (sq_nonneg ‖θ‖)
  nlinarith [sq_nonneg (‖mean w θ x‖ - 1)]

end KLP.Scalar
