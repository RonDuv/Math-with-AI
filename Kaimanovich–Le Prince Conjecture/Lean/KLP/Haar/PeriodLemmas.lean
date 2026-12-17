import KLP.Haar.Period

/-! Algebra of compactly supported sums on the quotient. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} (Γ : Subgroup (G d))
variable {E : Type*} [NormedAddCommGroup E]

theorem period_of_section {U : Set (G d)} (hu : InjOn (invProj Γ) U)
    {f : G d → E} (hf : Function.support f ⊆ U) {x : G d} (hx : x ∈ U) :
    period Γ f (invProj Γ x) = f x := by
  rw [period_invProj, tsum_eq_single (1 : Γ), one_smul]
  intro γ hγ
  by_contra hn
  have he := hu (hf hn) hx (invProj_smul γ x)
  have hval : γ.val * x = 1 * x := he.trans (one_mul x).symm
  exact hγ (Subtype.ext (mul_right_cancel hval))

theorem period_eq_zero {f : G d → E} {z : Z Γ}
    (h : ∀ x, invProj Γ x = z → f x = 0) : period Γ f z = 0 := by
  have hz (γ : Γ) : f (γ • reprZ Γ z) = 0 :=
    h _ ((invProj_smul γ _).trans (reprZ_spec Γ z))
  simp [period, hz]

theorem period_mul_right (f : G d → ℝ) (a : Z Γ → ℝ) (z : Z Γ) :
    period Γ (fun x => f x * a (invProj Γ x)) z = period Γ f z * a z := by
  simp only [period, invProj_smul, reprZ_spec, tsum_mul_right]

variable [DiscreteTopology Γ]

theorem summable_period {f : G d → E} (hf : HasCompactSupport f) (x : G d) :
    Summable (fun γ : Γ => f (γ • x)) := by
  obtain ⟨s, hs⟩ := finite_period Γ (isCompact_singleton (x := x)) hf
  exact summable_of_ne_finset_zero (s := s) (hs x (mem_singleton _))

theorem period_add {f g : G d → E} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (z : Z Γ) : period Γ (fun x => f x + g x) z = period Γ f z + period Γ g z :=
  (summable_period Γ hf _).tsum_add (summable_period Γ hg _)

theorem le_period {f : G d → ℝ} (hf : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) (x : G d) :
    f x ≤ period Γ f (invProj Γ x) := by
  rw [period_invProj]
  simpa only [one_smul] using (summable_period Γ hf x).le_tsum (1 : Γ) (fun γ _ => hn _)

variable [CompactSpace (Z Γ)]

theorem exists_period_one :
    ∃ ρ : G d → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ ∀ z, period Γ ρ z = 1 := by
  obtain ⟨f, hf, hK, _, h₀⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (domain Γ).compact isOpen_univ (subset_univ _)
  have hp (z : Z Γ) : 0 < period Γ f z := by
    obtain ⟨x, rfl⟩ := invProj_surjective Γ z
    obtain ⟨γ, hγ, _⟩ := (domain Γ).reps x
    have h1 : f (γ • x) = 1 := hf ((domain Γ).sub hγ)
    have he := le_period Γ hK (fun x => (h₀ x).1) (γ • x)
    rw [invProj_smul, h1] at he
    exact zero_lt_one.trans_le he
  let b := fun z => (period Γ f z)⁻¹
  have hb : Continuous b := (continuous_period Γ f.continuous hK).inv₀ (fun z => (hp z).ne')
  refine ⟨fun x => f x * b (invProj Γ x), f.continuous.mul (hb.comp (continuous_invProj Γ)),
    ?_, fun x => mul_nonneg (h₀ x).1 (inv_pos.mpr (hp _)).le, fun z => ?_⟩
  · exact hK.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
  · rw [period_mul_right]
    exact mul_inv_cancel₀ (hp z).ne'

end KLP.Haar
