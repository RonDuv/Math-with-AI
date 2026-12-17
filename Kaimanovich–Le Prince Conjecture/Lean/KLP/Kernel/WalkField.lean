import KLP.Kernel.Field

/-! The actual walk realizes the centered field on all of L², with exactly
the rank-one operator from the quotient calculation. -/

open KLP.Haar KLP.Shell MeasureTheory Set
open scoped KLP.Haar.Borel ComplexConjugate ComplexInnerProductSpace

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {R L D : ℝ} (C : Cutoffs Γ) (w : Walk Γ R L) {τ : positive 7 →* ℂ}

def walkField (hτ : Continuous τ) : KernelField Γ where
  val := C.kernel τ w.p
  cont := C.continuous_kernel hτ w.continuous_p
  compact := C.kernel_compact τ w.compact_p

def centeredOp (hτ : Continuous τ) : ZL2 Γ →L[ℂ] ZL2 Γ :=
  (walkAmp C w hτ).op - C.averagedCLM hτ w.p

def returnFn (hτ : Continuous τ) : C(Z Γ, ℂ) :=
  ⟨C.returnWeight τ, C.continuous_returnWeight hτ⟩

def baseFn (hτ : Continuous τ) : C(Z Γ, ℂ) :=
  ⟨C.base τ, C.continuous_base hτ⟩

theorem pairing_returnFn (hτ : Continuous τ) (v : ZL2 Γ) :
    pairing Γ v (returnFn C hτ) = C.ellCLM hτ v := by
  change pairing Γ v (returnFn C hτ) = ⟪C.dualVec hτ, v⟫
  rw [pairing_apply, mean_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multiplier_ae (dz Γ) (returnFn C hτ) v,
    asL2_ae Γ (⟨fun z => conj (C.returnWeight τ z),
      Complex.continuous_conj.comp (C.continuous_returnWeight hτ)⟩ : C(Z Γ, ℂ))] with z h1 h2
  change C.dualVec hτ z = conj (C.returnWeight τ z) at h2
  rw [h1, RCLike.inner_apply', h2, starRingEnd_self_apply]
  rfl

theorem walk_integral_row (hτ : Continuous τ) (z : Z Γ) :
    (∫ p, (walkField C w hτ).row p z ∂rightP 7) =
      (Cutoffs.averageFactor Γ τ w.p * C.base τ z) • returnFn C hτ := by
  ext y
  rw [ContinuousMap.integral_apply ((walkField C w hτ).row_integrable z)]
  exact C.integral_kernel hτ w.continuous_p w.compact_p w.bi_p z y

theorem walk_average (hτ : Continuous τ) (v : ZL2 Γ) :
    (∫ p, (walkField C w hτ).average v p ∂rightP 7) =
      Cutoffs.averageFactor Γ τ w.p • C.ellCLM hτ v • baseFn C hτ := by
  ext z
  rw [ContinuousMap.integral_apply ((walkField C w hτ).average_integrable v)]
  simp only [KernelField.average_apply]
  rw [(pairing Γ v).integral_comp_comm ((walkField C w hτ).row_integrable z),
    walk_integral_row, map_smul, pairing_returnFn, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc,
    mul_comm (C.base τ z)]
  rfl

theorem walk_centered (hτ : Continuous τ) (v : ZL2 Γ) :
    (walkField C w hτ).centered v = centeredOp C w hτ v := by
  rw [KernelField.centered_eq, walk_average, map_smul, map_smul]
  rfl

theorem centeredOp_apply (hτ : Continuous τ) (v : ZL2 Γ) :
    centeredOp C w hτ v =
      (walkAmp C w hτ).op v - Cutoffs.averageFactor Γ τ w.p • C.ellCLM hτ v • C.baseVec hτ := rfl

variable {C w}

theorem KernelBound.centered_norm (H : KernelBound R L D (C.kernel τ w.p))
    (hτ : Continuous τ) : ‖centeredOp C w hτ‖ ≤ 2 * D * mass := by
  have hd := H.pos
  have hm := mass_nonneg
  refine (centeredOp C w hτ).opNorm_le_bound (by positivity) fun v => ?_
  rw [← walk_centered]
  exact (walkField C w hτ).centered_bound (R := R) w.L_pos hd.le
    (fun z p y => (H.bound z p y).trans (mul_le_mul_of_nonneg_left (damped_le _ _ _) hd.le)) v

end KLP.Kernel
