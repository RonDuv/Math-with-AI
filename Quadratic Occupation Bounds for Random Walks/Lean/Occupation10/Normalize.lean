import Occupation10.Smoothing

/-! Normalization and the reduction to functions with controlled residual. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
noncomputable section
namespace Occupation10

variable {G : Type}

def normalized (f : G →₀ ℝ) := ‖f‖⁻¹ • f

theorem normalized_unit {f : G →₀ ℝ} (hne : f ≠ 0) : ‖normalized f‖ = 1 := by
  rw [normalized, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀]
  exact norm_ne_zero_iff.mpr hne

theorem normalized_nn {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ normalized f x := by
  rw [normalized, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (hf x)

theorem normalized_total (f : G →₀ ℝ) : (total (normalized f))^2 = volume f := by
  rw [normalized, total_smul, mul_pow, inv_pow, volume, div_eq_inv_mul]

variable [Group G] {S : Finset G}

theorem normalized_energy (S : Finset G) (f : G →₀ ℝ) :
    energy S (normalized f) = energy S f / ‖f‖^2 := by
  rw [normalized, energy, energy, div_eq_inv_mul]
  simp only [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f)),
    mul_pow, inv_pow, avg_mul]

theorem normalized_defect (S : Finset G) (f : G →₀ ℝ) :
    defect S (normalized f) = defect S f / ‖f‖^2 := by
  rw [normalized, defect, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, defect, div_eq_inv_mul]

theorem smooth [Infinite G] (hS : Marks S) {f : G →₀ ℝ}
    (hf : ∀ x, 0 ≤ f x) (hne : f ≠ 0) :
    let E := 2 * (energy S f / ‖f‖^2)
    ∃ v : G →₀ ℝ, (∀ x, 0 ≤ v x) ∧ ‖v‖ = 1 ∧ (total v)^2 ≤ 2 * volume f ∧
      0 < energy S v ∧ energy S v ≤ E ∧ defect S v ≤ E * energy S v := by
  obtain ⟨u, hu, ht, hl, he, hd⟩ := smooth_raw hS (normalized_nn hf) (normalized_unit hne)
  have hun : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hl
    norm_num at hl
  have hn := normalized_unit hun
  have hp : 0 < ‖u‖^2 := by linarith
  rw [normalized_energy] at he hd
  refine ⟨normalized u, normalized_nn hu, hn, ?_, energy_pos hS (norm_pos_iff.mp
    (by rw [hn]; norm_num)), ?_, ?_⟩
  · rw [normalized_total, volume, ht, normalized_total, div_le_iff₀ hp]
    have hvol : 0 ≤ volume f := (one_le_volume hf hne).trans' zero_le_one
    linarith only [mul_le_mul_of_nonneg_left hl hvol]
  · rw [normalized_energy, div_le_iff₀ hp]
    have hpos := div_nonneg (energy_nonneg S f) (sq_nonneg ‖f‖)
    linarith only [he, mul_le_mul_of_nonneg_left hl hpos]
  · rw [normalized_defect, normalized_energy, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hd hp.le

end Occupation10
