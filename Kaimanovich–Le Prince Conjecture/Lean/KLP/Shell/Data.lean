import KLP.Shell.Walk
import KLP.Shell.Counting
import KLP.Haar.Density

/-! Working data for one fixed shell. -/
open KLP.Haar KLP.Exterior MeasureTheory Filter
open scoped ENNReal QuotientGroup KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

structure Walk (Γ : Subgroup (G 7)) (R L : ℝ) where
  S : Finset (G 7)
  support : Restricted Γ (ψ kappa R L) S
  large : 1 ≤ L
  small : L ≤ R/8

variable {Γ : Subgroup (G 7)} {R L : ℝ}

theorem walks (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/8) :
    ∀ᶠ R : ℝ in atTop, Nonempty (Walk Γ R (c*R)) := by
  have hlim : Tendsto (fun R : ℝ => c*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  filter_upwards [gauge.eventually_step Γ hc, eventually_ge_atTop (0 : ℝ),
    hlim.eventually (eventually_ge_atTop (1 : ℝ))] with R hs hR hl
  obtain ⟨S,hS⟩ := hs
  exact ⟨⟨S,hS,hl,by linarith [mul_le_mul_of_nonneg_right hc' hR]⟩⟩

namespace Walk

variable (w : Walk Γ R L)

def M := ∑ g ∈ w.S, ψ kappa R L g
def p (g : G 7) : ℝ := ψ kappa R L g / w.M
def law := step R L w.S

theorem isLaw : Law Γ w.S w.law := w.support.law
theorem M_pos : 0 < w.M := w.support.pos
theorem p_nonneg (g : G 7) : 0 ≤ w.p g := div_nonneg (ψ_nonneg _ _ _ _) w.M_pos.le

theorem p_pos {g : G 7} (hg : g ∈ w.S) : 0 < w.p g :=
  div_pos ((w.support.support g).mp hg).2 w.M_pos

theorem p_sum : ∑ g ∈ w.S, w.p g = 1 := by
  unfold p
  rw [← Finset.sum_div]
  exact div_self w.M_pos.ne'

theorem p_inv (g : G 7) : w.p g⁻¹ = w.p g := by rw [p, p, gauge.ψ_inv]

theorem mem_inv (g : G 7) : g⁻¹ ∈ w.S ↔ g ∈ w.S := (symmetric_profile w.support g).1

theorem mem (g : G 7) (hg : g ∈ w.S) : g ∈ Γ := ((w.support.support g).mp hg).1

theorem p_zero {g : G 7} (hg : g ∈ Γ) (hn : g ∉ w.S) : w.p g = 0 := by
  have h : ψ kappa R L g = 0 :=
    le_antisymm (not_lt.mp fun hp => hn ((w.support.support g).mpr ⟨hg, hp⟩))
      (ψ_nonneg _ _ _ _)
  rw [p, h, zero_div]

theorem law_real (g : G 7) : (w.law g).toReal = w.p g :=
  ENNReal.toReal_ofReal (w.p_nonneg g)

theorem continuous_p : Continuous w.p :=
  (gauge.continuous_ψ R L).div_const _

include w in
theorem L_pos : 0 < L := zero_lt_one.trans_le w.large

include w in
theorem R_pos : 0 < R := by linarith [w.L_pos, w.small]

theorem shell (g : G 7) (hg : g ∈ w.S) : ‖kappa g-center R‖ < L :=
  (ψ_pos _ _ w.L_pos g).mp ((w.support.support g).mp hg).2

theorem regular (g : G 7) (hg : g ∈ w.S) : Regular (kappa g) (R/2) := by
  intro i j hij
  linarith [regular_support w.R_pos.le w.L_pos w.support hg i j hij, w.small]

end Walk
end KLP.Shell
