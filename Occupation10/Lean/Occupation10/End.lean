import Occupation10.HeatCorr

/-! From finite-energy improvement and the small-ball alternative to arbitrary walk laws. -/
set_option autoImplicit false
open scoped Classical ENNReal InnerProductSpace
noncomputable section

namespace Occupation10

theorem Heat.regular_case {G : Type} [Group G] {μ : G → ℝ≥0∞} {S : Finset G} {ℓ : G → ℕ}
    (hl : Law μ) (hm : Marks S) (hrep : Represents S ℓ) (hap : Approx S) (hi : Improve S) :
    Quadratic ℓ μ := by
  obtain ⟨D, K, ε, hD, hK, hε, hmove⟩ := hi
  have hi : Improvement S D K ε := ⟨hD, hK, hmove⟩
  obtain ⟨T, c, hc, hdrop⟩ := compare_mark hl hm
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast hm.1.card_pos
  let b := min ε (1 / (S.card : ℝ))
  have hb : 0 < b := lt_min hε (one_div_pos.mpr hcard)
  have hd := zero_lt_one.trans hD
  have hq := sub_pos.mpr ((div_lt_one (hd.trans hK)).mpr hK)
  let C := 4*D*(1-D/K)⁻¹ / (c*b)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro r hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 := zero_lt_one.trans_le hr1
  let t := b / (r : ℝ)^2
  have ht : 0 < t := by dsimp only [t]; positivity
  have hte : t ≤ ε :=
    (div_le_self hb.le (one_le_pow₀ hr1)).trans (min_le_left _ _)
  have ht' : (r : ℝ)^2 * S.card * t ≤ 1 := by
    rw [show (r : ℝ)^2 * S.card * t = b * S.card by
      dsimp only [t]; field_simp]
    exact (le_div_iff₀ hcard).mp (min_le_right _ _)
  obtain ⟨f, hf⟩ := near_min hap ht
  have hM := sq_pos_of_pos (norm_pos_iff.mpr hf.1.2.1)
  rw [← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_pow (Nat.cast_nonneg r), ← ENNReal.ofReal_mul hC]
  apply lift_cut μ ℓ r T
  intro F hT hF
  obtain ⟨hs, hs'⟩ := norm_sum hl hi hc (hdrop F hT) ht hte hf
  obtain ⟨ha, ha'⟩ := correlation_sum hl hF hf.1.1 hs
  refine by_overlap hl hF (B := ‖f‖^2/2) (by positivity) hf.1.1 hf.1.1
    (fun _ hx => overlap_lower hrep ht' hf.1.2.2 hx) ha ?_
  apply ha'.trans
  refine mul_le_mul_of_nonneg_left (hs'.trans ?_) (by norm_num)
  apply le_of_eq
  dsimp only [C, t]
  field_simp
  ring

/-- This deduction uses transience only in the small-ball branch. -/
theorem conclude {G : Type} [Group G] {ℓ : G → ℕ} {μ : G → ℝ≥0∞}
    (hw : WordLength ℓ) (hl : Law μ) (ht : Transient μ)
    (h : SmallBalls ℓ ∨ ∀ S : Finset G, Marks S → Improve S) : Quadratic ℓ μ := by
  rcases h with hs | hi
  · exact Heat.small_case hl ht hs
  obtain ⟨S, hm, h1, hrep⟩ := Heat.marking hw
  by_cases hap : Heat.Approx S
  · exact Heat.regular_case hl hm hrep hap (hi S hm)
  exact Heat.gap_case hl hm h1 hrep hap

end Occupation10
