import Occupation10.Drift

/-! Second moment and relative size of an increment over a finite block. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
noncomputable section
namespace Occupation10
open Cov (mean_block)
variable {G : Type} [Group G] {S : Finset G} {m : ℕ} {v : G →₀ ℝ}

def BlockVariance (S : Finset G) (m : ℕ) (v : G →₀ ℝ) : Prop :=
  ∀ w : G →₀ ℝ, block S m (fun z => ⟪w, rho z v - v⟫_ℝ^2) ≤
    2/5 * m * energy S v * ‖w‖^2

theorem delta_abs {t : ℝ} (ht : 0 < t) (x z : G)
    (hz : ‖rho z v - v‖^2 ≤ t^2 / 1000000) :
    |delta v x z / (t^2 + ‖rho x v - v‖^2)| ≤ 1/100 := by
  have hh := abs_real_inner_le_norm (direction v x) (rho z v - v)
  rw [direction_norm] at hh
  have hp : 0 < t^2 + ‖rho x v - v‖^2 := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, delta_eq, abs_le]
  have hsq := sq_nonneg (‖rho x v - v‖ - 100 * ‖rho z v - v‖)
  constructor <;> linarith only [hsq, hz, (abs_le.mp hh).1, (abs_le.mp hh).2, sq_nonneg t]

theorem delta_sq {t H : ℝ} (x z : G)
    (hz : (‖rho z v - v‖^2)^2 ≤ H * t^2 / 2000) :
    (delta v x z)^2 ≤ 21/5 * ⟪direction v x, rho z v - v⟫_ℝ^2 + 21 * (H * t^2 / 2000) := by
  rw [delta_eq]
  linarith only [hz, sq_nonneg (⟪direction v x, rho z v - v⟫_ℝ - 10 * ‖rho z v - v‖^2)]

theorem block_sq (hS : Marks S) (hv : BlockVariance S m v)
    {t : ℝ} (hm : 1 ≤ m)
    (hsmall : ((m:ℝ)^2 * S.card)^2 * energy S v ≤ t^2 / 2000)
    (x : G) :
    block S m (fun z => (delta v x z)^2) ≤
      17/10 * (m * energy S v) * (t^2 + ‖rho x v - v‖^2) := by
  let H := (m:ℝ) * energy S v
  have he := energy_nonneg S v
  have hmp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have heH : energy S v ≤ H := le_mul_of_one_le_left he hmp
  have hH : 0 ≤ H := he.trans heH
  have h := block_word_le S m (f := fun z => (delta v x z)^2)
    (g := fun z => 21/5 * ⟪direction v x, rho z v - v⟫_ℝ^2 + 21 * (H * t^2 / 2000))
    (fun w hw hl => by
      apply delta_sq
      have hw' := pow_le_pow_left₀ (sq_nonneg _) (short_word (v := v) w hw hl.le) 2
      rw [mul_pow] at hw'
      apply hw'.trans
      linarith only [mul_le_mul_of_nonneg_right hsmall he,
        mul_le_mul_of_nonneg_right heH (sq_nonneg t)])
  rw [(mean_block hS m).add, (mean_block hS m).const, (mean_block hS m).mul] at h
  have hvar := hv (direction v x)
  rw [direction_norm] at hvar
  change _ ≤ 17/10 * H * _
  change _ ≤ 2/5 * _ * _ * _ at hvar
  have hvar' : block S m (fun z => ⟪direction v x, rho z v - v⟫_ℝ^2) ≤
      2/5 * H * ‖rho x v - v‖^2 := by unfold H; rw [← mul_assoc (2/5)]; exact hvar
  linarith only [h, hvar', mul_nonneg hH (sq_nonneg t), mul_nonneg hH (sq_nonneg ‖rho x v - v‖)]

end Occupation10
