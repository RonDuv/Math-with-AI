import KLP.Haar.ZTopology
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The Hilbert space and the strongly continuous unitary right action on the quotient. -/

open Set MeasureTheory Topology
open scoped ENNReal ComplexInnerProductSpace KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]

abbrev ZL2 := Lp ℂ 2 (dz Γ)

def asL2 : C(Z Γ, ℂ) →L[ℂ] ZL2 Γ := ContinuousMap.toLp 2 (dz Γ) ℂ

theorem asL2_ae (f : C(Z Γ, ℂ)) : asL2 Γ f =ᵐ[dz Γ] f :=
  ContinuousMap.coeFn_toLp (dz Γ) f

theorem denseRange_asL2 : DenseRange (asL2 Γ) :=
  ContinuousMap.toLp_denseRange ℂ (dz Γ) ℂ ENNReal.ofNat_ne_top

theorem norm_sq_ZL2 (f : ZL2 Γ) : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂dz Γ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm.trans ?_
  rw [L2.inner_def]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K _

theorem norm_sq_asL2 (f : C(Z Γ, ℂ)) : ‖asL2 Γ f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂dz Γ := by
  rw [norm_sq_ZL2]
  exact integral_congr_ae ((asL2_ae Γ f).fun_comp (fun z => ‖z‖ ^ 2))

private def tr (g : G d) : ZL2 Γ →ₗᵢ[ℂ] ZL2 Γ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (zAct_preserving Γ g)

private theorem tr_ae (g : G d) (f : ZL2 Γ) :
    ∀ᵐ z ∂dz Γ, tr Γ g f z = f (zAct z g) :=
  Lp.coeFn_compMeasurePreserving f (zAct_preserving Γ g)

private theorem tr_one (f : ZL2 Γ) : tr Γ 1 f = f := by
  apply Lp.ext
  filter_upwards [tr_ae Γ 1 f] with z hz using by simpa only [zAct_one] using hz

private theorem tr_mul (g h : G d) (f : ZL2 Γ) : tr Γ (g * h) f = tr Γ g (tr Γ h f) := by
  apply Lp.ext
  have hm := (zAct_preserving Γ g).quasiMeasurePreserving
  filter_upwards [tr_ae Γ (g * h) f, tr_ae Γ g (tr Γ h f), hm.ae (tr_ae Γ h f)] with z h₁ h₂ h₃
  rw [h₁, h₂, zAct_mul]
  exact h₃.symm

/-- The right action in the left-coset model has argument z ↦ g⁻¹ • z. -/
def translate (g : G d) : ZL2 Γ ≃ₗᵢ[ℂ] ZL2 Γ :=
  LinearIsometryEquiv.ofSurjective (tr Γ g) (fun f =>
    ⟨tr Γ g⁻¹ f, by rw [← tr_mul, mul_inv_cancel, tr_one]⟩)

theorem translate_ae (g : G d) (f : ZL2 Γ) :
    ∀ᵐ z ∂dz Γ, translate Γ g f z = f (zAct z g) := tr_ae Γ g f

@[simp] theorem translate_one (f : ZL2 Γ) : translate Γ 1 f = f := tr_one Γ f

theorem translate_mul (g h : G d) (f : ZL2 Γ) :
    translate Γ (g * h) f = translate Γ g (translate Γ h f) := tr_mul Γ g h f

theorem continuous_translate (f : ZL2 Γ) : Continuous (fun g => translate Γ g f) := by
  let t (g : G d) : C(Z Γ, Z Γ) := ⟨fun z => zAct z g,
    continuous_const_smul (T := Z Γ) g⁻¹⟩
  have ht : Continuous t := ContinuousMap.continuous_of_continuous_uncurry t
    (by
      change Continuous (fun a : G d × Z Γ => a.1⁻¹ • a.2)
      exact continuous_fst.inv.smul continuous_snd)
  exact Continuous.compMeasurePreservingLp (μ := dz Γ) (ν := dz Γ)
    (continuous_const (y := f)) ht (fun g => zAct_preserving Γ g) ENNReal.ofNat_ne_top

end KLP.Haar
