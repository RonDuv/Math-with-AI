import Occupation10.CovVariance

/-! Uniform block covariance in the absence of a virtually indicable quotient. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
namespace Occupation10
noncomputable section
namespace Cov

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Finset G} (π : G →* E ≃ₗᵢ[ℝ] E)

theorem normalize (hS : Marks S) (n : ℕ) (v w : E)
    (he : 0 < avg S (fun s => ‖π s v - v‖ ^ 2))
    (hd : ‖((S.card : ℝ)⁻¹ • ∑ s ∈ S, (π s v - v))‖ ^ 2 ≤
      err n ^ 4 * avg S (fun s => ‖π s v - v‖ ^ 2))
    (hb : (2/5 : ℝ) * (↑(n+1) : ℝ) * avg S (fun s => ‖π s v - v‖ ^ 2) * ‖w‖ ^ 2 <
      block S (n+1) (fun x => ⟪w, π x v - v⟫_ℝ ^ 2)) :
    ∃ u a : E, ‖a‖ = 1 ∧ avg S (fun s => ‖π s u - u‖ ^ 2) = 1 ∧
      ‖((S.card : ℝ)⁻¹ • ∑ s ∈ S, (π s u - u))‖ ≤ err n ^ 2 ∧
      2 / 5 < block S (n+1) (fun g => ⟪a, π g u - u⟫_ℝ ^ 2) * err n := by
  let e := avg S (fun s => ‖π s v - v‖ ^ 2)
  have he' : 0 < e := he
  let c := (Real.sqrt e)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr he')
  have hc2 : c ^ 2 = e⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt he'.le]
  have hw : w ≠ 0 := by
    intro hz
    simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      inner_zero_left, (mean_block hS (n+1)).const, lt_self_iff_false] at hb
  have hp := norm_pos_iff.mpr hw
  refine ⟨c • v, ‖w‖⁻¹ • w, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  · simp only [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, avg_mul, hc2]
    exact inv_mul_cancel₀ he'.ne'
  · simp only [map_smul, ← smul_sub, ← Finset.smul_sum]
    rw [smul_comm, norm_smul, Real.norm_of_nonneg hc.le]
    let r := ‖(S.card : ℝ)⁻¹ • ∑ s ∈ S, (π s v - v)‖
    have hsq : (c * r)^2 ≤ (err n ^ 2)^2 := by
      rw [mul_pow, hc2]
      calc
        _ ≤ e⁻¹ * (err n ^ 4 * e) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = _ := by field_simp
    exact le_of_sq_le_sq hsq (sq_nonneg _)
  · have hcoef (g : G) :
        ⟪‖w‖⁻¹ • w, π g (c • v) - c • v⟫_ℝ ^ 2 =
          (e⁻¹ * (‖w‖ ^ 2)⁻¹) * ⟪w, π g v - v⟫_ℝ ^ 2 := by
      rw [map_smul, ← smul_sub, real_inner_smul_left, real_inner_smul_right,
        mul_pow, mul_pow, hc2, inv_pow]
      ring
    simp only [hcoef, (mean_block hS (n+1)).mul]
    have hn : 0 < (n:ℝ) + 1 := by positivity
    calc
      _ < block S (n+1) (fun g => ⟪w, π g v - v⟫_ℝ ^ 2) /
          (((n:ℝ) + 1) * e * ‖w‖ ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        rw [Nat.cast_succ] at hb
        unfold e
        linarith only [hb]
      _ = _ := by rw [err]; field_simp

end Cov

/-- Some common block has small variance along every direction, uniformly
over nonzero coboundaries whose squared drift is sufficiently small compared
with the step energy. -/
theorem covariance {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset G) (hS : Marks S) (hn : ¬ Indicable G) (π : G →* E ≃ₗᵢ[ℝ] E) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ c : ℝ, 0 < c ∧ ∀ v w : E,
      0 < avg S (fun s => ‖π s v - v‖ ^ 2) →
      ‖((S.card : ℝ)⁻¹ • ∑ s ∈ S, (π s v - v))‖ ^ 2 ≤ c * avg S (fun s => ‖π s v - v‖ ^ 2) →
      block S m (fun x => ⟪w, π x v - v⟫_ℝ ^ 2) ≤
        (2/5 : ℝ) * m * avg S (fun s => ‖π s v - v‖ ^ 2) * ‖w‖ ^ 2 := by
  by_contra h
  have fail (n : ℕ) : ∃ u a : E, ‖a‖ = 1 ∧ avg S (fun s => ‖π s u - u‖ ^ 2) = 1 ∧
      ‖((S.card : ℝ)⁻¹ • ∑ s ∈ S, (π s u - u))‖ ≤ Cov.err n ^ 2 ∧
      2 / 5 < block S (n+1) (fun g => ⟪a, π g u - u⟫_ℝ ^ 2) * Cov.err n := by
    by_contra hf
    apply h
    refine ⟨n+1, Nat.succ_pos n, Cov.err n ^ 4, pow_pos (Cov.err_pos n) _, ?_⟩
    intro v w he hd
    exact le_of_not_gt (fun hb => hf (Cov.normalize π hS n v w he hd hb))
  choose u a ha he hd hb using fail
  let T : Cov.Violation S π := {
    b n g := π g (u n) - u n
    w := a
    unit := ha
    one n := by rw [Cov.rep_one, sub_self]
    coc n g k := by rw [Cov.rep_mul, map_sub]; abel
    energy := he
    drift := hd
    large := hb
  }
  exact T.impossible hS hn

end
end Occupation10
