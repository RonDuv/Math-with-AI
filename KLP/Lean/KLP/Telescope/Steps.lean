import KLP.Telescope.Window
import KLP.Telescope.Far
import KLP.Telescope.Absorb

/-! Local estimates for the telescope after the constants are chosen. -/
open KLP.Haar KLP.Exterior KLP.Kernel KLP.Shell KLP.Prefix KLP.Moving KLP.Renewal KLP.Spectral
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {R L D δ : ℝ} {τ : P →* ℂ}

/-- The constants and analytic estimates for one induction step. -/
structure Data (A : Cutoffs Γ) (w : Walk Γ R L) (hτ : Continuous τ)
    (s : Splitting ℂ (ZL2 Γ)) (Q : Net D δ)
    (N C₁ P₀ : ℕ) (M Y β C η u ε D₀ X a : ℝ) : Prop where
  eq : s.T = (walkAmp A w hτ).op.toLinearMap
  terms : Terms s R C β η u
  near : NearBound A w hτ N M Y (3*D)
  edge : EdgeBound A w hτ N M β C ε δ D₀ C₁ P₀ (3*D) (12+4*Q.lipCost)
  cost : Cost X C Y Q.Q.card (24*firstMoment) C₁
  rates : Rates X a R η ε u P₀
  lower : 1 ≤ M
  long : 1 ≤ C₁
  fixed : 4 ≤ P₀
  radius : 112 ≤ D
  direction : 4*D₀ ≤ D
  cover : 56*(factorN C₁:ℝ) ≤ D
  high : 2*(C+1)*((factorN C₁:ℝ)+1) ≤ D

namespace Data
variable {A : Cutoffs Γ} {w : Walk Γ R L} {hτ : Continuous τ}
    {s : Splitting ℂ (ZL2 Γ)} {Q : Net D δ}
    {N C₁ P₀ : ℕ} {M Y β C η u ε D₀ X a : ℝ}
    (d : Data A w hτ s Q N C₁ P₀ M Y β C η u ε D₀ X a)
    {j l p : ℕ} {f g : C(Z Γ,ℂ)}
include d

theorem D_pos : 0 < D := by linarith [d.radius]
theorem M_pos : 0 < M := zero_lt_one.trans_le d.lower

theorem near_le (hj : j+l ≤ N) (h₀ : start P₀ l ≤ p) (h₁ : p ≤ stop C₁ j)
    (J : Finset Cell) (f : C(Z Γ,ℂ)) :
    ‖window A w hτ D J j p f‖ ≤ Y^p * M * decay (j-p) * ‖asL2 Γ f‖ := by
  have hp := (d.fixed.trans (start_ge _ _)).trans h₀
  have hn := prefix_pos d.long h₁ (by omega)
  exact near_bound d.near d.cost.Y_pos.le d.M_pos.le d.D_pos hn (by omega) (by omega) J f

theorem initial (hj : j+l ≤ N) (h₁ : start P₀ l ≤ stop C₁ j)
    (J : Finset Cell) (hf : Represents s (start P₀ l) l f) :
    ‖window A w hτ D J j (start P₀ l) f‖ ≤ budget a M j l := by
  have hp := d.fixed.trans (start_ge P₀ l)
  have hF := d.terms.first_rep d.cost.transfer (by omega) hf
  refine (d.near_le hj le_rfl h₁ J f).trans ?_
  refine le_trans ?_ (d.cost.start_bound d.rates d.lower d.fixed j l)
  exact mul_le_mul_of_nonneg_left hF (mul_nonneg
    (mul_nonneg (pow_nonneg d.cost.Y_pos.le _) d.M_pos.le) (decay_nonneg _))

theorem error (hj : j+l ≤ N) (h₀ : start P₀ l ≤ p) (h₁ : p ≤ stop C₁ j)
    (J : Finset Cell) (hf : Represents s p l f) (hg : Represents s (p-1) l g) :
    ‖window A w hτ D J j p (advance A w hτ g - f)‖ ≤ budget a M j l * ((1:ℝ)/2)^p := by
  have hp := (d.fixed.trans (start_ge _ _)).trans h₀
  have hF := d.terms.rep_err d.cost.transfer d.eq (by omega) hg hf
  refine (d.near_le hj h₀ h₁ J _).trans ?_
  refine le_trans ?_ (d.cost.error_bound d.rates d.lower j l hp)
  exact mul_le_mul_of_nonneg_left hF (mul_nonneg
    (mul_nonneg (pow_nonneg d.cost.Y_pos.le _) d.M_pos.le) (decay_nonneg _))

theorem boundary (hj : j+l ≤ N) (h₀ : start P₀ l ≤ p) (h₁ : p ≤ stop C₁ j)
    (J : Finset Cell) (ht : Terminal g (R*p) β C (C^p * Real.exp (-η*R*l))) :
    ‖batch R J (fun B => run A w hτ (j-p+1) (discrepancy w (j-p) p D B) g)‖ ≤
      budget a M j l * ((1:ℝ)/2)^p := by
  have hp₀ := (start_ge _ _).trans h₀
  have hp := d.fixed.trans hp₀
  have hn := prefix_pos d.long h₁ (by omega)
  refine le_trans ?_ (d.cost.edge_bound d.rates d.lower j l (by omega : 1 ≤ p))
  exact discrepancy_bound Q d.edge d.rates.large d.radius d.direction d.M_pos.le
    (by omega) hp₀ ((prefix_long h₁).trans (Nat.le_succ _)) (by omega) J ht

theorem difference (hj : j+l ≤ N) (h₀ : start P₀ l ≤ p) (h₁ : p ≤ stop C₁ j)
    (J : Finset Cell) (hf : Represents s p l f) (hg : Represents s (p-1) l g)
    (ht : Terminal g (R*p) β C (C^p * Real.exp (-η*R*l))) :
    ‖window A w hτ D J j p f - window A w hτ D J j (p-1) g‖ ≤
      2 * (budget a M j l * ((1:ℝ)/2)^p) := by
  have hp := (d.fixed.trans (start_ge _ _)).trans h₀
  rw [window_step A w hτ D J (by omega) (h₁.trans (stop_le _ _)),two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (d.boundary hj h₀ h₁ J ht) (d.error hj h₀ h₁ J hf hg))

end Data
end KLP.Telescope
