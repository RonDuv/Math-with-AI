import KLP.Haar.Amplitude
import KLP.Haar.KernelIntegral
import KLP.Haar.KernelSupport
import KLP.Haar.Rank

/-! The lifted transfer and the averaged term as bounded Hilbert-space operators. -/

open Set MeasureTheory Topology
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar.Cutoffs

variable {d : ℕ} {Γ : Subgroup (G d)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (C : Cutoffs Γ) {τ : positive d →* ℂ} {w : G d → ℝ}

theorem continuous_diagonal (hτ : Continuous τ) (hw : Continuous w) :
    Continuous (fun a : positive d × Z Γ =>
      C.kernel τ w a.2 a.1 (zAct a.2 a.1.val)) := by
  have hm : Continuous (fun a : positive d × Z Γ => zAct a.2 a.1.val) :=
    continuous_fst.subtype_val.inv.smul continuous_snd
  have h := (C.continuous_kernel hτ hw).comp
    (continuous_snd.prodMk (continuous_fst.prodMk hm))
  dsimp only [Function.comp_def] at h
  exact h

def amplitude (hτ : Continuous τ) (hw : Continuous w) (hc : HasCompactSupport w) :
    Amplitude Γ where
  val p := ⟨fun z => C.kernel τ w z p (zAct z p.val),
    by
      have h := (C.continuous_diagonal hτ hw).comp
        ((continuous_const (y := p)).prodMk (continuous_id (X := Z Γ)))
      dsimp only [Function.comp_def, id_eq] at h
      exact h⟩
  continuous := ContinuousMap.continuous_of_continuous_uncurry _ (C.continuous_diagonal hτ hw)
  compact := by
    obtain ⟨B, hB, hs⟩ := C.kernel_compact τ hc
    refine HasCompactSupport.of_support_subset_isCompact hB ?_
    intro p hp
    by_contra hn
    apply hp
    ext z
    exact Classical.byContradiction fun h => hn (hs z p (zAct z p.val) h)

theorem amplitude_apply (hτ : Continuous τ) (hw : Continuous w) (hc : HasCompactSupport w)
    (p : positive d) (z : Z Γ) :
    (C.amplitude hτ hw hc).val p z = C.kernel τ w z p (zAct z p.val) := rfl

theorem op_eq_T (hτ : Continuous τ) (hw : Continuous w) (hc : HasCompactSupport w)
    {S : Finset (G d)} (hS : ∀ g ∈ S, g ∈ Γ) (hz : ∀ g ∈ Γ, g ∉ S → w g = 0)
    (F : C(Z Γ, ℂ)) :
    (C.amplitude hτ hw hc).op (asL2 Γ F) =
      asL2 Γ ⟨C.T τ S w F, C.continuous_T hτ _ _ F.continuous⟩ :=
  (C.amplitude hτ hw hc).op_asL2_eq _ _ (C.T_kernel τ hτ hS hz F.continuous)

theorem continuous_base (hτ : Continuous τ) : Continuous (C.base τ) :=
  C.continuous_J hτ continuous_const

theorem continuous_returnWeight (hτ : Continuous τ) : Continuous (C.returnWeight τ) := by
  refine continuous_period Γ ((hτ.comp (continuous_pPart d)).mul
    (Complex.continuous_ofReal.comp C.continuous_ξ)) ?_
  refine HasCompactSupport.of_support_subset_isCompact C.compact_ξ ?_
  intro x hx
  exact subset_tsupport _ fun he => hx (by simp [he])

def baseVec (hτ : Continuous τ) : ZL2 Γ :=
  asL2 Γ ⟨C.base τ, C.continuous_base hτ⟩

def dualVec (hτ : Continuous τ) : ZL2 Γ :=
  asL2 Γ ⟨fun z => conj (C.returnWeight τ z),
    Complex.continuous_conj.comp (C.continuous_returnWeight hτ)⟩

def ellCLM (hτ : Continuous τ) : ZL2 Γ →L[ℂ] ℂ := innerSL ℂ (C.dualVec hτ)

theorem ellCLM_eq (hτ : Continuous τ) (F : C(Z Γ, ℂ)) :
    C.ellCLM hτ (asL2 Γ F) = C.ell τ F := by
  change ⟪C.dualVec hτ, asL2 Γ F⟫ = _
  rw [L2.inner_def, C.ell_eq hτ F.continuous]
  refine integral_congr_ae ?_
  unfold dualVec
  filter_upwards [asL2_ae Γ (⟨fun z => conj (C.returnWeight τ z),
    Complex.continuous_conj.comp (C.continuous_returnWeight hτ)⟩ : C(Z Γ, ℂ)),
    asL2_ae Γ F] with z h1 h2
  simp only [h1, h2, ContinuousMap.coe_mk, RCLike.inner_apply', starRingEnd_self_apply]

@[simp] theorem ellCLM_baseVec (hτ : Continuous τ) : C.ellCLM hτ (C.baseVec hτ) = 1 := by
  rw [baseVec, C.ellCLM_eq]
  exact C.ell_base _

def averagedCLM (hτ : Continuous τ) (w : G d → ℝ) : ZL2 Γ →L[ℂ] ZL2 Γ :=
  averageFactor Γ τ w • (C.ellCLM hτ).smulRight (C.baseVec hτ)

theorem averagedCLM_apply (hτ : Continuous τ) (w : G d → ℝ) (F : ZL2 Γ) :
    C.averagedCLM hτ w F = averageFactor Γ τ w • C.ellCLM hτ F • C.baseVec hτ := rfl

theorem averagedCLM_ae (hτ : Continuous τ) (hw : Continuous w) (hc : HasCompactSupport w)
    (hbi : BiRotation w) (F : C(Z Γ, ℂ)) :
    ∀ᵐ z ∂dz Γ, C.averagedCLM hτ w (asL2 Γ F) z = C.averaged τ w F z := by
  rw [averagedCLM_apply, C.ellCLM_eq]
  filter_upwards [Lp.coeFn_smul (averageFactor Γ τ w) (C.ell τ F • C.baseVec hτ),
    Lp.coeFn_smul (C.ell τ F) (C.baseVec hτ),
    asL2_ae Γ (⟨C.base τ, C.continuous_base hτ⟩ : C(Z Γ, ℂ))] with z h1 h2 h3
  change C.baseVec hτ z = C.base τ z at h3
  simp only [h1, h2, Pi.smul_apply, h3, smul_eq_mul, C.averaged_rank hτ hw hc hbi F.continuous]
  ac_rfl

end KLP.Haar.Cutoffs
