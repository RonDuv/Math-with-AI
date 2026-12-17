import KLP.Haar.HilbertEndpoint
import KLP.Scalar.Phase

/-! The normalized finite walk in the quotient realization, including the
concrete oscillatory characters and the exact zero-frequency endpoint. -/

open KLP.Haar KLP.Shell KLP.Exterior MeasureTheory KLP.Scalar
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP

variable {Γ : Subgroup (G 7)} {R L : ℝ}

namespace Shell.Walk

variable (w : Walk Γ R L)

theorem ambient_shell {g : G 7} (hg : w.p g ≠ 0) :
    ‖kappa g - center R‖ < L := by
  apply (ψ_pos _ _ w.L_pos _).mp
  refine lt_of_le_of_ne (ψ_nonneg _ _ _ _) (Ne.symm ?_)
  intro he
  exact hg (by rw [p, he, zero_div])

theorem compact_p : HasCompactSupport w.p := by
  obtain ⟨K, hK, hs⟩ := gauge.window_compact R w.L_pos
  refine HasCompactSupport.of_support_subset_isCompact hK fun g hg => hs g ?_
  exact (ψ_pos _ _ w.L_pos g).mpr (w.ambient_shell hg)

theorem bi_p : BiRotation w.p := by
  intro k l g
  rw [p, p, ψ, ψ, ← Subgroup.coe_inv, kappa_mul_right, kappa_mul_left]

end Shell.Walk

namespace Kernel

structure UnitPhase (τ : positive 7 →* ℂ) (A : ℝ) : Prop where
  cont : Continuous τ
  unit : ∀ p, ‖τ p‖ = 1
  lip : ∀ p q, ‖τ p - τ q‖ ≤ A * ‖weight p - weight q‖

theorem phase_unit {θ : Weight 7} {A : ℝ} (hL : 1 ≤ L) (hθ : 6 * ‖θ‖ ≤ A) :
    UnitPhase (tilt (phase L θ)) A := by
  refine ⟨continuous_tilt _, fun p => wave_norm _ _ _, fun p q => ?_⟩
  have hp := zero_lt_one.trans_le hL
  exact (wave_lipschitz hp θ (weight p) (weight q)).trans
    ((div_le_self (by positivity) hL).trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _)))

variable [DiscreteTopology Γ] [CompactSpace (Z Γ)] (C : Cutoffs Γ)
  (w : Walk Γ R L) {τ : positive 7 →* ℂ}

def walkAmp (hτ : Continuous τ) : Amplitude Γ :=
  C.amplitude hτ w.continuous_p w.compact_p

theorem walkAmp_val (hτ : Continuous τ) (p : positive 7) (z : Z Γ) :
    (walkAmp C w hτ).val p z = C.kernel τ w.p z p (zAct z p.val) := rfl

theorem walk_op_eq_T (hτ : Continuous τ) (F : C(Z Γ, ℂ)) :
    (walkAmp C w hτ).op (asL2 Γ F) =
      asL2 Γ ⟨C.T τ w.S w.p F, C.continuous_T hτ _ _ F.continuous⟩ :=
  C.op_eq_T hτ w.continuous_p w.compact_p w.mem (fun _ => w.p_zero) _

theorem negative_of_walk_bound {M : ℝ}
    (hb : ∀ n : ℕ, ‖((walkAmp C w (continuous_tilt 0)).op.toLinearMap ^ n)
      (C.baseVec (continuous_tilt 0))‖ ≤ M) : ¬ Question :=
  C.negative_of_operator_bound (by decide) w.isLaw w.continuous_p w.compact_p w.mem
    (fun _ => w.p_zero) w.law_real hb

theorem negative_of_phase_bound {M : ℝ}
    (hb : ∀ n : ℕ, ‖((walkAmp C w (continuous_tilt (phase L 0))).op.toLinearMap ^ n)
      (C.baseVec (continuous_tilt (phase L 0)))‖ ≤ M) : ¬ Question := by
  refine negative_of_walk_bound C w (M := M) ?_
  simpa only [phase_zero] using hb

end Kernel
end KLP
