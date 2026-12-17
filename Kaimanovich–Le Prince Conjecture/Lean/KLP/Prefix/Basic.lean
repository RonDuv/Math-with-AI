import KLP.Prefix.Chart
import KLP.Haar.KernelIntegral

/-! Masked prefixes of the lifted transfer. The real-valued mask depends
only on the output rotation and the group product. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

abbrev Mask := G 7 → C(K, ℝ)

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {R L : ℝ} (A : Cutoffs Γ) (w : Walk Γ R L) {τ : P →* ℂ} (hτ : Continuous τ)
    (n : ℕ) (S : Finset (G 7)) (b : Mask) (F : C(Z Γ, ℂ))

def masked (τ : P →* ℂ) (k : K) :=
  ∑ g ∈ S, (b g k : ℂ) * (w.coeff n g * tiltedPush τ g (A.I τ F) k)

include hτ in
theorem continuous_masked : Continuous (masked A w n S b F τ) := by
  refine continuous_finsetSum _ fun g _ =>
    (Complex.continuous_ofReal.comp (b g).continuous).mul (continuous_const.mul ?_)
  exact ((Complex.continuous_ofReal.comp (continuous_jacobian_real g)).mul
    (hτ.comp (continuous_outputP g))).mul ((A.continuous_I hτ F.continuous).comp (continuous_act _))

def piece : Chart A where
  val := A.liftTerm τ (masked A w n S b F τ)
  cont := A.continuous_liftTerm hτ (continuous_masked A w hτ n S b F)
  compact := A.compact_liftTerm _ _
  supp := (A.liftTerm_supported _ _).trans (preimage_mono A.support_χ)

theorem piece_formula (k : K) (u : P) :
    (piece A w hτ n S b F).val (k.val * u.val) =
    A.χ u * (τ u⁻¹ * ∑ g ∈ S, (b g k : ℂ) *
      ((w.term n g k : ℂ) * τ (outputP g k) * A.I τ F (act g⁻¹ k))) := by
  simp only [piece, Cutoffs.liftTerm, kPart_mul, pPart_mul, masked]
  simp only [tiltedPush, Walk.term, Complex.ofReal_mul, mul_assoc]

theorem piece_map : ⇑(piece A w hτ n S b F).map =
    A.J τ (masked A w n S b F τ) := rfl

theorem piece_fixed (hS : ∀ g ∈ S, g ∈ Γ) (k : K) (u : P) :
    (piece A w hτ n S b F).val (k.val*u.val) =
    ∑ g ∈ S, (w.coeff n g : ℂ) * b g k *
      (A.sourceWeight u * ∫ p, A.stepIntegrand τ F (k.val*u.val) g p ∂rightP 7) := by
  simp only [piece, Cutoffs.liftTerm, kPart_mul, pPart_mul, masked, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [A.source_step τ F (hS g hg)]
  ring

end KLP.Prefix
