import KLP.Telescope.Indices
import KLP.Telescope.Rates

/-! Domination of all fixed losses by one exponential in the suffix
length. The constants for the near and edge estimates are independent. -/
open KLP.Renewal
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {A C Y I F M a R η ε u D : ℝ} {P C₁ p l j : ℕ}

structure Cost (A C Y I F : ℝ) (C₁ : ℕ) : Prop where
  base : 1 ≤ A
  transfer : 1 ≤ C
  near : 1 ≤ Y
  net : 0 ≤ I
  far : 0 ≤ F
  heavy : (4*(C+1))^(factorN C₁) ≤ A
  initial : 4*Y*C ≤ A
  boundary : 4*(I+1)*C ≤ A
  remote : 4*(F+1) ≤ A

theorem exists_cost (hC : 1 ≤ C) (hY : 1 ≤ Y) (hI : 0 ≤ I) (hF : 0 ≤ F)
    (C₁ : ℕ) : ∃ A : ℝ, Cost A C Y I F C₁ := by
  refine ⟨max 1 (max ((4*(C+1))^(factorN C₁))
    (max (4*Y*C) (max (4*(I+1)*C) (4*(F+1))))),?_⟩
  exact ⟨le_max_left ..,hC,hY,hI,hF,le_max_of_le_right (le_max_left ..),
    le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left ..))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))⟩

def budget (a M : ℝ) (j l : ℕ) := a * M * (decay j * decay l)

theorem budget_nonneg (ha : 0 < a) (hM : 1 ≤ M) (j l : ℕ) : 0 ≤ budget a M j l :=
  mul_nonneg (mul_nonneg ha.le (zero_le_one.trans hM)) (mul_nonneg (decay_nonneg _) (decay_nonneg _))

theorem budget_le {b : ℝ} (hab : a ≤ b) (hM : 1 ≤ M) (j l : ℕ) :
    budget a M j l ≤ budget b M j l :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (zero_le_one.trans hM))
    (mul_nonneg (decay_nonneg _) (decay_nonneg _))

theorem half_pow_le (p : ℕ) : ((1:ℝ)/2)^p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

namespace Cost
variable (c : Cost A C Y I F C₁)
include c

theorem C_pos : 0 < C := zero_lt_one.trans_le c.transfer
theorem Y_pos : 0 < Y := zero_lt_one.trans_le c.near

theorem power {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ C+1)
    (hp : j ≤ factorN C₁ * p) : x^j ≤ A^p * decay j := by
  have hC := c.C_pos
  refine (le_mul_of_one_le_right (by positivity : 0 ≤ x^j) (decay_lower j)).trans ?_
  rw [← mul_assoc,mul_comm (x^j) (4^j),← mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (decay_nonneg _)
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℝ) ≤ 4)) j).trans ?_
  refine (pow_le_pow_right₀ (by linarith : 1 ≤ 4*(C+1)) hp).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) c.heavy _

theorem remote_power (hj : 1 ≤ j) : F ≤ A^j * decay j := by
  have hF := c.far
  refine (le_mul_of_one_le_right hF (decay_lower j)).trans ?_
  rw [← mul_assoc,mul_comm F]
  refine mul_le_mul_of_nonneg_right ?_ (decay_nonneg _)
  refine (mul_le_mul_of_nonneg_left (show F ≤ (F+1)^j from
    (by linarith : F ≤ F+1).trans (le_self_pow₀ (by linarith) (by omega : j ≠ 0)))
    (by positivity : (0:ℝ) ≤ 4^j)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) c.remote _

theorem near_power (j p : ℕ) :
    Y^p * C^p * decay (j-p) ≤ A^p * decay j := by
  have hY := c.Y_pos
  have hC := c.C_pos
  refine (mul_le_mul_of_nonneg_left (decay_shift j p) (by positivity : 0 ≤ Y^p*C^p)).trans ?_
  rw [← mul_assoc,mul_comm (Y^p*C^p),← mul_pow,← mul_pow,← mul_assoc 4 Y C]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c.initial p)
    (decay_nonneg _)

theorem net_power (j : ℕ) (hp : 1 ≤ p) :
    I * C^p * decay (j-p+1) ≤ A^p * decay j := by
  have hI := c.net
  have hC := c.C_pos
  have hi : I ≤ (I+1)^p :=
    (by linarith : I ≤ I+1).trans (le_self_pow₀ (by linarith) (by omega : p ≠ 0))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ C^p))
    ((decay_anti (Nat.le_succ _)).trans (decay_shift j p))
    (decay_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc,mul_comm ((I+1)^p*C^p),← mul_pow,← mul_pow,← mul_assoc 4 (I+1) C]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) c.boundary p)
    (decay_nonneg _)

end Cost
end KLP.Telescope
