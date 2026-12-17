import KLP.Haar.Hilbert
import KLP.Haar.Multiplier

/-! L² operators formed by integrating weighted right translations. Integrability
is strong on each vector, with the L¹ norm of the uniform amplitude as bound. -/

open Set MeasureTheory Topology
open scoped ENNReal ComplexInnerProductSpace KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} {Γ : Subgroup (G d)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]

def rightShiftZ (g : G d) (f : C(Z Γ, ℂ)) : C(Z Γ, ℂ) :=
  ⟨fun z => f (zAct z g), f.continuous.comp (continuous_const_smul (T := Z Γ) g⁻¹)⟩

omit [DiscreteTopology Γ] [CompactSpace (Z Γ)] in
theorem continuous_rightShiftZ (f : C(Z Γ, ℂ)) :
    Continuous (fun g => rightShiftZ g f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun a : G d × Z Γ => f (a.1⁻¹ • a.2))
  exact f.continuous.comp (continuous_fst.inv.smul continuous_snd)

theorem translate_asL2 (g : G d) (f : C(Z Γ, ℂ)) :
    translate Γ g (asL2 Γ f) = asL2 Γ (rightShiftZ g f) := by
  apply Lp.ext
  have hm := (zAct_preserving Γ g).quasiMeasurePreserving
  filter_upwards [translate_ae Γ g (asL2 Γ f), hm.ae (asL2_ae Γ f),
    asL2_ae Γ (rightShiftZ g f)] with z h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

structure Amplitude (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (Z Γ)] where
  val : positive d → C(Z Γ, ℂ)
  continuous : Continuous val
  compact : HasCompactSupport val

namespace Amplitude

variable (A : Amplitude Γ)

def atP (p : positive d) : ZL2 Γ →L[ℂ] ZL2 Γ :=
  (multiplier (dz Γ) (A.val p)).comp (translate Γ p.val).toContinuousLinearEquiv.toContinuousLinearMap

theorem atP_apply (p : positive d) (f : ZL2 Γ) :
    A.atP p f = multiplier (dz Γ) (A.val p) (translate Γ p.val f) := rfl

theorem atP_ae (p : positive d) (f : ZL2 Γ) :
    ∀ᵐ z ∂dz Γ, A.atP p f z = A.val p z * f (zAct z p.val) := by
  filter_upwards [multiplier_ae (dz Γ) (A.val p) (translate Γ p.val f),
    translate_ae Γ p.val f] with z h1 h2
  rw [A.atP_apply, h1, h2]

theorem atP_bound (p : positive d) (f : ZL2 Γ) : ‖A.atP p f‖ ≤ ‖A.val p‖ * ‖f‖ := by
  rw [A.atP_apply]
  exact (multiplier_bound _ _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem continuous_atP (f : ZL2 Γ) : Continuous (fun p => A.atP p f) := by
  simp only [atP_apply]
  exact ((multiplier (dz Γ)).continuous.comp A.continuous).clm_apply
    ((continuous_translate Γ f).comp continuous_subtype_val)

theorem integrable_atP (f : ZL2 Γ) : Integrable (fun p => A.atP p f) (rightP d) := by
  apply (A.continuous_atP f).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact A.compact ?_
  intro p hp
  apply subset_tsupport
  exact fun h => hp (by dsimp only; rw [atP_apply, h, map_zero]; rfl)

theorem integrable_norm : Integrable (fun p => ‖A.val p‖) (rightP d) :=
  (A.continuous.integrable_of_hasCompactSupport A.compact).norm

private def opLinear : ZL2 Γ →ₗ[ℂ] ZL2 Γ where
  toFun f := ∫ p, A.atP p f ∂rightP d
  map_add' f g := by
    simp only [map_add, integral_add (A.integrable_atP f) (A.integrable_atP g)]
  map_smul' c f := by simp only [map_smul, integral_smul, RingHom.id_apply]

private theorem opLinear_bound (f : ZL2 Γ) :
    ‖A.opLinear f‖ ≤ (∫ p, ‖A.val p‖ ∂rightP d) * ‖f‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (A.integrable_norm.mul_const _) (.of_forall fun p =>
    A.atP_bound p f)

def op : ZL2 Γ →L[ℂ] ZL2 Γ :=
  A.opLinear.mkContinuous (∫ p, ‖A.val p‖ ∂rightP d) A.opLinear_bound

theorem op_apply (f : ZL2 Γ) : A.op f = ∫ p, A.atP p f ∂rightP d := rfl

theorem op_norm : ‖A.op‖ ≤ ∫ p, ‖A.val p‖ ∂rightP d :=
  A.op.opNorm_le_bound (integral_nonneg fun _ => norm_nonneg _) A.opLinear_bound

def slice (f : C(Z Γ, ℂ)) (p : positive d) : C(Z Γ, ℂ) :=
  A.val p * rightShiftZ p.val f

theorem integrable_slice (f : C(Z Γ, ℂ)) : Integrable (A.slice f) (rightP d) := by
  have hm : Continuous (A.slice f) :=
    A.continuous.mul ((continuous_rightShiftZ f).comp continuous_subtype_val)
  apply hm.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact A.compact
  intro p hp
  apply subset_tsupport
  exact fun h => hp (by rw [slice, h, zero_mul])

theorem op_asL2 (f : C(Z Γ, ℂ)) :
    A.op (asL2 Γ f) = asL2 Γ (∫ p, A.slice f p ∂rightP d) := by
  rw [A.op_apply, ← (asL2 Γ).integral_comp_comm (A.integrable_slice f)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [A.atP_apply, translate_asL2]
  exact multiplier_asL2 _ _ _

theorem op_asL2_eq (f F : C(Z Γ, ℂ))
    (h : ∀ z, F z = ∫ p, A.val p z * f (zAct z p.val) ∂rightP d) :
    A.op (asL2 Γ f) = asL2 Γ F := by
  rw [A.op_asL2]
  congr 1
  ext z
  rw [ContinuousMap.integral_apply (A.integrable_slice f), h]
  rfl

end Amplitude
end KLP.Haar
