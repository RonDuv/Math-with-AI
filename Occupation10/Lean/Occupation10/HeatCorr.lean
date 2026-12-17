import Occupation10.HeatImprove
import Occupation10.HeatPotential

/-! Applying the level estimate to the lazy walk, then summing its correlations. -/
set_option autoImplicit false
open scoped Classical ENNReal InnerProductSpace
noncomputable section

namespace Occupation10.Heat
variable {G : Type} [Group G] {μ : G → ℝ≥0∞} {S F : Finset G} {f : G →₀ ℝ}
  {D K ε c t : ℝ}

theorem norm_sum (hl : Law μ) (hi : Improvement S D K ε) (hc : 0 < c)
    (hdrop : ∀ v : G →₀ ℝ, c * energy S v ≤ ‖v‖^2 - ‖P μ F v‖^2)
    (ht : 0 < t) (hte : t ≤ ε) (hf : AlmostMin S t f) :
    Summable (fun n => ‖(P μ F)^[n] f‖^2) ∧
      (∑' n, ‖(P μ F)^[n] f‖^2) ≤ 2*D*‖f‖^2*(1-D/K)⁻¹ / (c*t) := by
  refine sequence_sum (zero_lt_one.trans hi.hD) hi.hK (sq_nonneg _) (mul_pos hc ht)
    (fun _ => sq_nonneg _) ?_ ?_
  · intro n
    rw [Function.iterate_succ_apply']
    exact pow_le_pow_left₀ (norm_nonneg _) (P_norm hl _ _) _
  · intro n hu
    have hv := Pn_pos (μ := μ) (F := F) hf.1.1 n
    have hM := pow_le_pow_left₀ (norm_nonneg _) (Pn_norm hl F f n) 2
    obtain ⟨j, hj, he⟩ := find_level hi hte hf hv hu hM (Pn_total hl F hf.1.1 n)
    refine ⟨j, hj, ?_⟩
    have hD := zero_lt_one.trans hi.hD
    rw [Function.iterate_succ_apply', mul_assoc]
    refine (mul_le_mul_of_nonneg_left he hc.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hdrop _) (by positivity)

theorem correlation_sum (hl : Law μ) (hF : ∀ s ∈ F, s⁻¹ ∈ F)
    (hf : ∀ x, 0 ≤ f x) (hs : Summable (fun n => ‖(P μ F)^[n] f‖^2)) :
    Summable (fun n => ⟪(P μ F)^[n] f,f⟫_ℝ) ∧
      (∑' n, ⟪(P μ F)^[n] f,f⟫_ℝ) ≤ 2 * (∑' n, ‖(P μ F)^[n] f‖^2) := by
  let a (n : ℕ) := ⟪(P μ F)^[n] f,f⟫_ℝ
  have ha (n : ℕ) : 0 ≤ a n := inner_pos (Pn_pos hf n) hf
  have he (n : ℕ) : a (2*n) ≤ ‖(P μ F)^[n] f‖^2 := by
    dsimp only [a]
    rw [two_mul, Function.iterate_add_apply, Pn_adj hl hF, real_inner_self_eq_norm_sq]
  have ho (n : ℕ) : a (2*n+1) ≤ ‖(P μ F)^[n] f‖^2 := by
    dsimp only [a]
    rw [two_mul, add_assoc, Function.iterate_add_apply, Pn_adj hl hF,
      Function.iterate_succ_apply', sq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (P_norm hl F _)
      (norm_nonneg _))
  have hse := Summable.of_nonneg_of_le (fun n => ha _) he hs
  have hso := Summable.of_nonneg_of_le (fun n => ha _) ho hs
  have ha' := HasSum.even_add_odd (f := a) hse.hasSum hso.hasSum
  refine ⟨ha'.summable, ?_⟩
  change (∑' n, a n) ≤ _
  rw [ha'.tsum_eq, two_mul]
  exact add_le_add (hse.tsum_le_tsum he hs) (hso.tsum_le_tsum ho hs)

end Occupation10.Heat
