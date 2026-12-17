import KLP.Kernel.BaseMass

/-! The normalized continuous representative and the rank-one
decomposition with coefficient in the integral-one direction. -/

open KLP.Haar KLP.Shell KLP.Scalar
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  (C : Cutoffs Γ) {R L D : ℝ} {τ : positive 7 →* ℂ}

def normalizedBase (hτ : Continuous τ) : ZL2 Γ := (baseMass C hτ)⁻¹ • C.baseVec hτ

def normalizedFn (hτ : Continuous τ) : C(Z Γ,ℂ) := (baseMass C hτ)⁻¹ • baseFn C hτ

theorem asL2_normalizedFn (hτ : Continuous τ) :
    asL2 Γ (normalizedFn C hτ) = normalizedBase C hτ := by
  rw [normalizedFn,map_smul]
  rfl

@[simp] theorem normalized_zero (L : ℝ) :
    normalizedBase C (continuous_tilt (phase L 0)) = C.baseVec (continuous_tilt (phase L 0)) := by
  simp only [phase_zero,normalizedBase,baseMass_zero,inv_one,one_smul]

variable {C} {hτ : Continuous τ}

theorem baseMass_ne (hb : 1/2 ≤ ‖baseMass C hτ‖) : baseMass C hτ ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hb)

theorem baseMass_inv (hb : 1/2 ≤ ‖baseMass C hτ‖) : ‖(baseMass C hτ)⁻¹‖ ≤ 2 := by
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (baseMass_ne hb))]
  linarith

theorem mean_normalized (hb : 1/2 ≤ ‖baseMass C hτ‖) : mean Γ (normalizedBase C hτ) = 1 := by
  rw [normalizedBase,map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ (baseMass_ne hb)

theorem base_eq_smul (hb : 1/2 ≤ ‖baseMass C hτ‖) :
    C.baseVec hτ = baseMass C hτ • normalizedBase C hτ := by
  rw [normalizedBase,smul_smul,mul_inv_cancel₀ (baseMass_ne hb),one_smul]

theorem normalized_rank (w : Walk Γ R L) (hb : 1/2 ≤ ‖baseMass C hτ‖) (f : ZL2 Γ) :
    (walkAmp C w hτ).op f =
      (Cutoffs.averageFactor Γ τ w.p * C.ellCLM hτ f * baseMass C hτ) • normalizedBase C hτ +
       centeredOp C w hτ f := by
  rw [centeredOp_apply, mul_smul, ← base_eq_smul hb, mul_smul, add_comm, sub_add_cancel]

theorem normalized_splitting (w : Walk Γ R L) (hb : 1/2 ≤ ‖baseMass C hτ‖)
    (f : ZL2 Γ) : ∃ a : ℂ,
      (walkAmp C w hτ).op f = a • normalizedBase C hτ + centeredOp C w hτ f :=
  ⟨_, normalized_rank w hb f⟩

namespace PacketBounds

variable (H : PacketBounds C τ D)
include H

theorem normalized_bound (hb : 1/2 ≤ ‖baseMass C hτ‖) :
    ZBound (2*D) (normalizedFn C hτ) := by
  have hi := baseMass_inv hb
  refine ⟨mul_nonneg (by norm_num) H.pos.le,fun z => ?_,fun z g hg => ?_⟩
  · rw [normalizedFn,ContinuousMap.smul_apply,norm_smul]
    exact mul_le_mul hi (H.base.val z) (norm_nonneg _) (by norm_num)
  rw [normalizedFn,ContinuousMap.smul_apply,ContinuousMap.smul_apply,← smul_sub,
    norm_smul,mul_assoc]
  exact mul_le_mul hi (H.base.move z g hg) (norm_nonneg _) (by norm_num)

theorem normalized_continuous (hb : 1/2 ≤ ‖baseMass C hτ‖) :
    ∃ F : C(Z Γ,ℂ), asL2 Γ F = normalizedBase C hτ ∧ ZBound (2*D) F :=
  ⟨_,asL2_normalizedFn _ _,H.normalized_bound hb⟩

theorem normalized_norm (hb : 1/2 ≤ ‖baseMass C hτ‖) : ‖normalizedBase C hτ‖ ≤ 2*D := by
  rw [← asL2_normalizedFn]
  exact (H.normalized_bound hb).L2_le

theorem normalized_lip (hb : 1/2 ≤ ‖baseMass C hτ‖) (g : G 7) (hg : inc g ≤ 1) :
    ‖normalizedBase C hτ - translate Γ g (normalizedBase C hτ)‖ ≤ 2*D*inc g := by
  rw [← asL2_normalizedFn]
  exact (H.normalized_bound hb).L2_lip _ hg

end PacketBounds
end KLP.Kernel
