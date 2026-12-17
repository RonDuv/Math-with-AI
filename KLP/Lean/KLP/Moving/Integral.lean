import KLP.Moving.Positive
import KLP.Moving.Period

/-! Integration at a fixed increment and summation over the prefix. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling KLP.Spectral
open MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    (A : Cutoffs Γ) {R L : ℝ} (w : Walk Γ R L) {τ : P →* ℂ}
    (hτ : Continuous τ) (n : ℕ) (S : Finset (G 7)) (m : Mask) (F : C(Z Γ, ℂ))
    {i : Fin 7} (hi : i ≠ 0) (high : Bool) (Q s : ℝ)

def leg (τ : P →* ℂ) (g x : G 7) (y : P → G 7) (p : P) : ℂ :=
  τ p * Ready.item A F g x p (m g) (y p)

def row (τ : P →* ℂ) (g x : G 7) (y : P → G 7) :=
  ∫ p, leg A m F τ g x y p ∂rightP 7

def approx (τ : P →* ℂ) (x : G 7) : ℂ :=
  ∑ g ∈ S, (w.coeff n g : ℂ) * row A m F τ g x (fun p => model hi high g x p Q s)

theorem continuous_model (g x : G 7) :
    Continuous (fun p : P => model hi high g x p Q s) := by
  cases high
  · have hc : Continuous (fun p : P => (change g x p).val) :=
      continuous_subtype_val.comp ((continuous_const (y := upper g (kPart x))).mul
        ((continuous_pPart _).comp (cont_end g x)))
    exact (cont_end g x).mul ((hc.inv.mul continuous_const).mul hc)
  · exact cont_end g x

include hτ in
theorem int_leg (g x : G 7) {y : P → G 7} (hy : Continuous y) :
    Integrable (leg A m F τ g x y) (rightP 7) := by
  have hh := Complex.continuous_ofReal.comp (A.continuous_ξ.comp (cont_end g x))
  refine (hτ.mul ((continuous_const.mul hh).mul
    (F.continuous.comp ((continuous_invProj Γ).comp hy)))).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (compact_end A.compact_ξ g x) ?_
  intro p hp
  exact subset_tsupport _ (show A.ξ (endPoint g x p) ≠ 0 from fun h =>
    hp (by simp [h]))


theorem row_eq {g : G 7} (hg : g ∈ Γ) (x : G 7) :
    row A m F τ g x (endPoint g x) =
      m g (kPart x) * (Kernel.source A x * ∫ p, A.stepIntegrand τ F x g p ∂rightP 7) := by
  rw [row,←integral_const_mul,←integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rw [leg,Ready.item,amp,end_projection hg]
  simp only [Cutoffs.stepIntegrand,endPoint]
  ring

theorem piece_row (hS : ∀ g ∈ S, g ∈ Γ) (x : G 7) :
    (piece A w hτ n S m F).val x =
      ∑ g ∈ S, (w.coeff n g : ℂ) * row A m F τ g x (endPoint g x) := by
  rw [← factor x,piece_fixed _ _ _ _ _ _ _ hS]
  exact Finset.sum_congr rfl fun g hg => by
    rw [row_eq _ _ _ (hS g hg), kPart_mul, Kernel.source, pPart_mul, mul_assoc]

theorem approx_high (hS : ∀ g ∈ S, g ∈ Γ) :
    approx A w n S m F hi true Q s τ = (piece A w hτ n S m F).val :=
  funext fun x => (piece_row A w hτ n S m F hS x).symm

theorem approx_supp :
    Function.support (approx A w n S m F hi high Q s τ) ⊆ pPart ⁻¹' A.U := by
  intro x hx
  apply A.support_χ
  apply subset_tsupport
  intro he
  change A.χ (pPart x) = 0 at he
  exact hx (by simp [approx,row,leg,Ready.item,amp,Kernel.source,Cutoffs.sourceWeight,he])

end KLP.Moving
