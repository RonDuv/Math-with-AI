import KLP.Arithmetic
import KLP.Exterior.Gauge
import KLP.Shell.Step

/-! A family of genuine symmetric probability laws on one fixed lattice.
Their supports have regular fundamental weights and generate as positive words. -/
open Filter KLP.Haar KLP.Exterior
open scoped QuotientGroup ENNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

def Regular (t : Weight 7) (ρ : ℝ) : Prop :=
  ∀ i j : Fin 7, i < j → ρ ≤ height t i - height t j

theorem extend_bound (s t : Weight 7) (n : ℕ) :
    |extendWeight s n - extendWeight t n| ≤ ‖s - t‖ := by
  cases n with
  | zero => simp
  | succ n =>
    by_cases h : n < 7 - 1
    · simpa only [extendWeight, dite_eq_left h, Real.norm_eq_abs, Pi.sub_apply] using
        norm_le_pi_norm (s-t) ⟨n,h⟩
    · simp [extendWeight, h]

theorem height_bound (s t : Weight 7) (i : Fin 7) :
    |height s i - height t i| ≤ 2 * ‖s - t‖ := by
  have h := abs_sub_le_iff.mp (extend_bound s t i.val)
  have h' := abs_sub_le_iff.mp (extend_bound s t (i.val+1))
  rw [height, height, abs_sub_le_iff]
  constructor <;> linarith

theorem Regular.near {s : Weight 7} {ρ : ℝ} (hs : Regular s ρ) (t : Weight 7) :
    Regular t (ρ - 4 * ‖t-s‖) := by
  intro i j hij
  have hi := abs_sub_le_iff.mp (height_bound t s i)
  have hj := abs_sub_le_iff.mp (height_bound t s j)
  linarith [hs i j hij]

theorem regular_center {R : ℝ} (hR : 0 ≤ R) : Regular (center R) R :=
  fun _ _ hij => center_gap _ _ _ hij hR

theorem regular_support {R L : ℝ} {Γ : Subgroup (G 7)} {S : Finset (G 7)}
    (hR : 0 ≤ R) (hL : 0 < L) (h : Restricted Γ (ψ kappa R L) S)
    {g : G 7} (hg : g ∈ S) : Regular (kappa g) (R - 4*L) := by
  have ht := (ψ_pos kappa R hL g).mp ((h.support g).mp hg).2
  intro i j hij
  linarith [(regular_center hR).near (kappa g) i j hij]

theorem symmetric_profile {Γ : Subgroup (G 7)} {S : Finset (G 7)} {R L : ℝ}
    (h : Restricted Γ (ψ kappa R L) S) (g : G 7) :
    (g⁻¹ ∈ S ↔ g ∈ S) ∧ prob (ψ kappa R L) S g⁻¹ = prob (ψ kappa R L) S g := by
  simp only [h.support, Subgroup.inv_mem_iff, prob, gauge.ψ_inv, and_self]

def step (R L : ℝ) (S : Finset (G 7)) := prob (ψ kappa R L) S

/-- The lattice, support and law clauses of the negative answer, simultaneously. -/
theorem exists_regular_walk :
    ∃ Γ : Subgroup (G 7), Lattice Γ ∧ CompactSpace ((G 7) ⧸ Γ) ∧
      (∀ k ∈ Γ, Rotation k → k = 1) ∧
      ∀ c : ℝ, 0 < c → c ≤ 1/8 →
      ∀ᶠ R : ℝ in atTop, ∃ S : Finset (G 7),
        Restricted Γ (ψ kappa R (c*R)) S ∧ Law Γ S (step R (c*R) S) ∧
        (∀ g ∈ S, Regular (kappa g) (R/2)) ∧
        (∀ g, (g⁻¹ ∈ S ↔ g ∈ S) ∧ step R (c*R) S g⁻¹ = step R (c*R) S g) := by
  obtain ⟨Γ,hd,hc,hk⟩ := KLP.exists_arithmetic_lattice
  refine ⟨Γ, lattice_of_compact Γ, hc, hk, fun c hp hsmall => ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), gauge.eventually_step Γ hp] with R hR hs
  obtain ⟨S,hS⟩ := hs
  refine ⟨S,hS,hS.law,fun g hg i j hij => ?_,symmetric_profile hS⟩
  linarith [regular_support hR.le (mul_pos hp hR) hS hg i j hij,
    mul_le_mul_of_nonneg_right hsmall hR.le]

end KLP.Shell
