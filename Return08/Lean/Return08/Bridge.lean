import Return08.Criterion
import Return08.Roots
import Return08.Estimate
import Return08.Extract

/-! Correspondence with the boundary, root limsup and unsquared
formulation. This also records the constant from the manuscript. -/

set_option autoImplicit false
noncomputable section
namespace Return08

/-- The original inequality with graph nonamenability and the root limsup. -/
def GraphQuestion : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), Marking S → Nonamenable S →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      returnProb S n ≤ C * rootRate S ^ n * (n : ℝ) ^ (-(3/2 : ℝ))

theorem question_iff_graph : Question ↔ GraphQuestion := by
  constructor
  · intro h G inst S hm he
    exact (returnBound_iff_rootRate hm).mp (h G S hm (radius_of_expansion hm he))
  · intro h G inst S hm hr
    exact (returnBound_iff_rootRate hm).mpr (h G S hm (expansion_of_radius hm hr))

variable {G : Type} [Group G] {S : Finset G}

/-- The explicit, nonoptimized constant in Theorem 1, for every n ≥ 1. -/
theorem explicit_bound (hm : Marking S) (he : Nonamenable S) (n : ℕ) (hn : 1 ≤ n) :
    returnProb S n ≤
      (512 * (S.card : ℝ) ^ (3/2 : ℝ) / (Real.sqrt (rootRate S) * (1-rootRate S)^2)) *
        rootRate S ^ n * (n : ℝ) ^ (-(3/2 : ℝ)) := by
  rw [rootRate_eq_spectralRadius hm]
  have hr := radius_of_expansion hm he
  have hp := radius_pos hm
  have hd := degree_pos hm
  have hg := sub_pos.mpr hr
  have hs := Real.sqrt_pos_of_pos hp
  have hpow := Real.rpow_pos_of_pos hd (3/2)
  apply (unsquared_at hm hn (by positivity)).mp
  have hsq : ((S.card : ℝ) ^ (3/2 : ℝ)) ^ 2 = (S.card : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  rw [div_pow, mul_pow (512 : ℝ), hsq, mul_pow (Real.sqrt _), Real.sq_sqrt hp.le]
  refine (squared_estimate hm hr _ (discounted_bound hm hr) n hn).trans_eq ?_
  field_simp
  ring

end Return08
end
