import KLP.Telescope.Steps

/-! Stop the recurrence before the prefixes become short. The remaining
unmasked transfer errors are controlled by the full operator norm. -/
open KLP.Haar KLP.Exterior KLP.Kernel KLP.Shell KLP.Prefix KLP.Moving KLP.Renewal
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope.Data

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {R L D δ : ℝ} {τ : P →* ℂ}
    {A : Cutoffs Γ} {w : Walk Γ R L} {hτ : Continuous τ}
    {s : Splitting ℂ (ZL2 Γ)} {Q : Net D δ}
    {N C₁ P₀ : ℕ} {M Y β C η u ε D₀ X a : ℝ}
    (d : Data A w hτ s Q N C₁ P₀ M Y β C η u ε D₀ X a)
    {j l p : ℕ}
include d

theorem windows (hj : j+l ≤ N) (h₀ : start P₀ l ≤ p) (h₁ : p ≤ stop C₁ j)
    (J : Finset Cell) :
    ∃ f : C(Z Γ,ℂ), Represents s p l f ∧
      Terminal f (R*(p+1:ℕ)) β C (C^(p+1) * Real.exp (-η*R*l)) ∧
      ‖window A w hτ D J j p f‖ ≤ budget a M j l * (3 - 2 * ((1:ℝ)/2)^p) := by
  induction p,h₀ using Nat.le_induction with
  | base =>
    obtain ⟨f,hf,ht⟩ := d.terms.rep (d.fixed.trans (start_ge _ _)) (start_long P₀ l)
    refine ⟨f,hf,ht,(d.initial hj h₁ J hf).trans ?_⟩
    exact le_mul_of_one_le_right (budget_nonneg d.rates.pos d.lower j l)
      (by linarith [half_pow_le (start P₀ l)])
  | succ p h₀ ih =>
    obtain ⟨g,hg,ht,hg'⟩ := ih (Nat.le_of_succ_le h₁)
    have hp := (d.fixed.trans (start_ge _ _)).trans h₀
    have hl := (start_long _ _).trans h₀
    obtain ⟨f,hf,ht'⟩ := d.terms.rep (show 4 ≤ p+1 by omega) (by omega : l+2 ≤ p+1)
    refine ⟨f,hf,ht',?_⟩
    have hd := d.difference hj (Nat.le_succ_of_le h₀) h₁ J hf hg ht
    refine (norm_le_norm_add_norm_sub' _ (window A w hτ D J j p g)).trans
      ((add_le_add hg' hd).trans_eq ?_)
    rw [pow_succ]
    ring

theorem stopped (hj : j+l ≤ N) (h : start P₀ l ≤ stop C₁ j)
    {J : Finset Cell} (hJ : ∀ B ∈ J, ‖label B‖ ≤ D*stop C₁ j/2) :
    ‖batch R J (fun _ => s.G j (s.F l))‖ ≤ 4 * budget a M j l := by
  obtain ⟨f,hf,_,hw⟩ := d.windows hj h le_rfl J
  have hp := (d.fixed.trans (start_ge _ _)).trans h
  have hn := prefix_pos d.long le_rfl (by omega : 1 ≤ stop C₁ j)
  have hc := cover_radius (by omega : 1 ≤ stop C₁ j) d.cover
  have hs := d.terms.window_recover d.cost.transfer d.eq d.rates.eta d.D_pos
    (by omega) hn hc hJ hf
  refine hs.trans ((add_le_add hw (d.cost.final_bound d.rates d.lower hp l)).trans ?_)
  have hb := budget_nonneg d.rates.pos d.lower j l
  have hu : 3 - 2 * ((1:ℝ)/2)^(stop C₁ j) ≤ 3 := sub_le_self _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu hb]

theorem outside (hj : 0 < j) (h : start P₀ l ≤ stop C₁ j)
    {J : Finset Cell} (hJ : ∀ B ∈ J, D*stop C₁ j/2 < ‖label B‖) :
    ‖batch R J (fun _ => s.G j (s.F l))‖ ≤ budget a M j l := by
  obtain ⟨f,hf,hb⟩ := d.terms.regular j l hj
  have hp := (d.fixed.trans (start_ge _ _)).trans h
  have hl := (start_long _ _).trans h
  have hD := d.D_pos
  rw [← hf]
  exact (far_le w.R_pos (by positivity) hJ hb).trans
    (d.cost.far_bound d.rates d.lower hj (by omega) (by omega) d.high)

theorem packet (hj : 0 < j) (hjN : j+l ≤ N) :
    ‖s.G j (s.F l)‖ ≤ 5 * budget a M j l := by
  have hb := budget_nonneg d.rates.pos d.lower j l
  rcases lt_or_ge (stop C₁ j) (start P₀ l) with h|h
  · refine ((d.terms.first j l hj).trans (d.cost.early d.rates d.lower d.fixed h)).trans ?_
    linarith
  rw [show 5 * budget a M j l = 4 * budget a M j l + budget a M j l by ring]
  exact split_cells (R:=R) (D:=D*stop C₁ j/2) (by positivity)
    (fun _ => d.stopped hjN h) (fun _ => d.outside hj h)

theorem packets {gain : ℝ} (hg : 5*a ≤ gain) :
    PacketBounds s C (gain*M) N := by
  refine ⟨fun l _ => ?_,fun j l hj hjN => ?_⟩
  · exact (d.terms.resets l).trans (mul_le_mul_of_nonneg_left (d.rates.resets l) d.cost.C_pos.le)
  refine (d.packet hj hjN).trans (le_trans ?_ (budget_le hg d.lower j l))
  unfold budget
  exact le_of_eq (by ring)

end KLP.Telescope.Data
