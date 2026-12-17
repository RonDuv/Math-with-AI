import RankTest.Basic

/-! # Numerical constants in the binary rank comparison -/

set_option autoImplicit false

namespace LiouvilleProblem.Exterior

theorem scalar_upper_math {n u m D X r : ℝ} (hn : 16 ≤ n) (hu : 1 ≤ u)
    (hm : 0 ≤ m) (hu' : u = m*D)
    (hr : r ≤ 1 + (u * (6*n^6) + n^6 * (m*X+u)))
    (hx : X ≤ D * (n^3 + 2*n^6 * n⁻¹^10 + 2)) :
    n^3 * r ≤ 100*u*(n^6)^2 := by
  have hn' : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hi : n^6 * n⁻¹^10 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ hn' (by decide)
  have he : m*X ≤ u*(n^3+4) := by
    apply (mul_le_mul_of_nonneg_left hx hm).trans
    rw [← mul_assoc, ← hu']
    exact mul_le_mul_of_nonneg_left (by linarith only [hi]) hu0
  have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ n^6 by positivity)
  have h1 : 1 ≤ u*n^6 := one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ hn')
  have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hn') (show 0 ≤ u*n^6 by positivity)
  have hr' : r ≤ 100*u*n^9 := by linarith only [hr,hb,h1,h2]
  exact (mul_le_mul_of_nonneg_left hr' (show 0 ≤ n^3 by positivity)).trans_eq (by ring)

theorem scalar_lower_math {n u m D X r : ℝ} (hn : 16 ≤ n) (hu : 1 ≤ u)
    (hm : 0 ≤ m) (hu' : u = m*D)
    (hr : m*X ≤ 3*r + n^6*u) (hx : D * (n^6)^2 ≤ 4096*n*X) :
    100*u*(n^6)^2 ≤ 2^23*n*r := by
  have hn0 : 0 < n := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hi : (8192 : ℝ) ≤ n^5 := by
    calc
      (8192 : ℝ) ≤ 16^5 := by norm_num
      _ ≤ n^5 := pow_le_pow_left₀ (by norm_num) hn _
  have he := mul_le_mul_of_nonneg_left hi (show 0 ≤ u*n^7 by positivity)
  have hb := mul_le_mul_of_nonneg_left hx hm
  rw [← mul_assoc, ← hu'] at hb
  have h1 := mul_le_mul_of_nonneg_left hr hn0.le
  have h2 : 0 ≤ u*n^12 := by positivity
  linarith only [he,hb,h1,h2]

end LiouvilleProblem.Exterior
