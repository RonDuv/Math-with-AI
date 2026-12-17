import RankTest.Assemble
import RankTest.Shorten
import Exterior

/-! Arbitrarily strong finite tests with common alphabet and bounded weight ratios. -/
set_option autoImplicit false
namespace LiouvilleProblem.RankTest
open Filter

theorem separated : Separated := by
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (16 * ((2:ℝ)^23)^2 / ε)
  obtain ⟨N, ⟨h⟩, hn, hdN⟩ :=
    (Bank.eventually_detector.and
      ((eventually_ge_atTop 16).and (eventually_ge_atTop d))).exists
  have hN : 0 < N := by omega
  have hc : 16 * ((2:ℝ)^23)^2 ≤ ε*N := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp (hd.le.trans (by exact_mod_cast hdN))
  obtain ⟨t,hL,hP,hQ⟩ := h.scalar hn
  refine shorten t hε (2^23*N) (by positivity) ?_ hQ ?_
  · calc
      _ = 8*2^23*N := (Nat.mul_assoc _ _ _).symm
      _ ≤ N^11*N := Nat.mul_le_mul_right _
        ((show 8*2^23 ≤ 16^11 by decide).trans (Nat.pow_le_pow_left hn 11))
      _ = N^12 := (pow_succ _ _).symm
      _ ≤ t.L := hL
  · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^3 by positivity)
    calc
      _ = 16 * ((2:ℝ)^23)^2 * (N:ℝ)^2 * ((N:ℝ)^3 * t.r) := by ring
      _ ≤ 16 * ((2:ℝ)^23)^2 * (N:ℝ)^2 * t.L :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ ε*N * (N:ℝ)^2 * t.L := by gcongr
      _ = _ := by ring

end LiouvilleProblem.RankTest
