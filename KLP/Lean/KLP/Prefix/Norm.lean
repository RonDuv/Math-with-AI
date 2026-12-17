import KLP.Prefix.Basic
import KLP.Prefix.Ordinary

/-! The simultaneous bound for masked lifts. No differentiability is
needed here, and the same estimate gives exponential tails in the defect. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {R L C M r D : ℝ} (A : Cutoffs Γ) (w : Walk Γ R L)
    {τ : P →* ℂ} (hτ : Continuous τ) (hu : ∀ p, ‖τ p‖ = 1)
    (n : ℕ) (S : Finset (G 7)) (b : Cell → Mask) (F : C(Z Γ, ℂ))

include hu in
theorem norm_I (k : K) :
    ‖A.I τ F k‖ ≤ (covol Γ)⁻¹ * (Weighting.target A).average (fun z => ‖F z‖) k := by
  rw [Cutoffs.I, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (covol_pos _)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
    (inv_nonneg.mpr (covol_pos Γ).le)
  simp only [Cutoffs.returnTerm, Weighting.average, Weighting.target, norm_mul, hu, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (A.nonneg_ξ _)]

def Supported (S : Finset (G 7)) (R r D M : ℝ) (B : Cell) (f : Mask) : Prop :=
  ∀ g ∈ S, ∀ k, |f g k| ≤ M ∧ (f g k ≠ 0 → admits R r D B k g)

include hu in
theorem piece_ordinary (J : Finset Cell)
    (hs : ∀ B ∈ J, Supported S R r D M B (b B)) :
    Ordinary w n S r D J (fun B => piece A w hτ n S (b B) F)
      (M * (covol Γ)⁻¹) (Weighting.source A) (Weighting.target A) (fun z => ‖F z‖) := by
  classical
  intro k B hB u
  rw [piece_formula, norm_mul, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (A.nonneg_χ _)]
  have hn := A.nonneg_χ u
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_subset (Finset.filter_subset
    (admits R r D B k) S) ?_).symm) (Finset.sum_le_sum ?_)
  · intro g hg he
    have he' : b B g k = 0 := by
      by_contra hh
      exact he (Finset.mem_filter.mpr ⟨hg,(hs B hB g hg k).2 hh⟩)
    simp only [he', Complex.ofReal_zero, zero_mul, norm_zero, mul_zero]
  · intro g hg
    rw [norm_mul, norm_mul, norm_mul, hu, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (w.term_nonneg _ _ _)]
    have hd := (hs B hB g (Finset.mem_filter.mp hg).1 k).1
    have he := mul_le_mul hd (norm_I A hu F (act g⁻¹ k))
      (norm_nonneg _) ((abs_nonneg _).trans hd)
    convert mul_le_mul_of_nonneg_left he (mul_nonneg hn (w.term_nonneg n g k)) using 1
    · ring
    · simp only [Weighting.source]
      ring

end KLP.Prefix
