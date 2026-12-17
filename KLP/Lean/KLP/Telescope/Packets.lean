import KLP.Telescope.Stop

/-! The stopped telescope with constants independent of the walk, tilt,
induction index and induction bound. -/
open KLP.Haar KLP.Exterior KLP.Kernel KLP.Shell KLP.Prefix KLP.Moving KLP.Renewal
  KLP.Spectral Filter
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

theorem exists_radius (C D₀ : ℝ) (C₁ : ℕ) :
    ∃ D : ℝ, 112 ≤ D ∧ 4*D₀ ≤ D ∧ 56*(factorN C₁:ℝ) ≤ D ∧
      2*(C+1)*((factorN C₁:ℝ)+1) ≤ D := by
  refine ⟨max 112 (max (4*D₀) (max (56*(factorN C₁:ℝ)) (2*(C+1)*((factorN C₁:ℝ)+1)))),
    le_max_left ..,le_max_of_le_right (le_max_left ..),
    le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
    le_max_of_le_right (le_max_of_le_right (le_max_right ..))⟩

/-- Choose the prefix parameters and net first. Then any fixed gain is
available at large R, provided the input packet gain u is sufficiently
small. No rate of convergence for the input gain is required. -/
theorem packets {C β η ε δ D₀ D Y gain : ℝ} {C₁ P₀ : ℕ}
    (hC : 1 ≤ C) (hη : 0 < η) (hε : 0 < ε)
    (hc : 1 ≤ C₁) (hP : 4 ≤ P₀)
    (hd : 112 ≤ D) (hd₀ : 4*D₀ ≤ D) (hd₁ : 56*(factorN C₁:ℝ) ≤ D)
    (hd₂ : 2*(C+1)*((factorN C₁:ℝ)+1) ≤ D)
    (Q : Net D δ) (hY : 1 ≤ Y) (hg : 0 < gain) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)] {L : ℝ}
        (A : Cutoffs Γ) (w : Walk Γ R L) {τ : P →* ℂ} (hτ : Continuous τ)
        (N : ℕ) (M : ℝ), 1 ≤ M → ∀ s : Splitting ℂ (ZL2 Γ),
      s.T = (walkAmp A w hτ).op.toLinearMap → Terms s R C β η u →
      NearBound A w hτ N M Y (3*D) →
      EdgeBound A w hτ N M β C ε δ D₀ C₁ P₀ (3*D) (12+4*Q.lipCost) →
      PacketBounds s C (gain*M) N := by
  let a := min 1 (gain/5)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have hga : 5*a ≤ gain := by linarith [show a ≤ gain/5 from min_le_right ..]
  obtain ⟨X,c⟩ := exists_cost hC hY (Nat.cast_nonneg Q.Q.card)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) firstMoment_nonneg) C₁
  obtain ⟨u,hu,he⟩ := exists_rates c.base ha (min_le_left ..) hη hε P₀
  refine ⟨u,hu,?_⟩
  filter_upwards [he] with R hr
  intro Γ _ _ L A w τ hτ N M hM s hT ht hn hb
  have d : Data A w hτ s Q N C₁ P₀ M Y β C η u ε D₀ X a :=
    ⟨hT,ht,hn,hb,c,hr,hM,hc,hP,hd,hd₀,hd₁,hd₂⟩
  exact d.packets hga

end KLP.Telescope
