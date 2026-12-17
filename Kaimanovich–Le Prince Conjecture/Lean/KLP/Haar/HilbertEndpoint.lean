import KLP.Haar.Operator
import KLP.Haar.LiftNorm

/-! Exact orbit equality and the direct endpoint from a uniform Hilbert-space
bound. No uniqueness theorem for the stationary measure is required. -/

open Set MeasureTheory Topology
open scoped ENNReal ComplexInnerProductSpace KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar.Cutoffs

variable {d : ℕ} {Γ : Subgroup (G d)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (C : Cutoffs Γ) {τ : positive d →* ℂ} {w : G d → ℝ} {S : Finset (G d)}

theorem continuous_iterate_T (hτ : Continuous τ) (S : Finset (G d)) (w : G d → ℝ)
    (n : ℕ) : Continuous ((C.T τ S w)^[n] (C.base τ)) := by
  induction n with
  | zero => exact C.continuous_base hτ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact C.continuous_T hτ S w ih

theorem op_pow_baseVec (hτ : Continuous τ) (hw : Continuous w) (hc : HasCompactSupport w)
    (hS : ∀ g ∈ S, g ∈ Γ) (hz : ∀ g ∈ Γ, g ∉ S → w g = 0) (n : ℕ) :
    ((C.amplitude hτ hw hc).op.toLinearMap ^ n) (C.baseVec hτ) =
      asL2 Γ ⟨(C.T τ S w)^[n] (C.base τ), C.continuous_iterate_T hτ S w n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    refine (C.op_eq_T hτ hw hc hS hz
      ⟨(C.T τ S w)^[n] (C.base τ), C.continuous_iterate_T hτ S w n⟩).trans ?_
    apply congrArg (asL2 Γ)
    apply ContinuousMap.ext
    intro z
    exact congrFun (Function.iterate_succ_apply' (C.T τ S w) n (C.base τ)).symm z

theorem norm_sq_op_pow (hτ : Continuous τ) (hw : Continuous w) (hc : HasCompactSupport w)
    (hS : ∀ g ∈ S, g ∈ Γ) (hz : ∀ g ∈ Γ, g ∉ S → w g = 0) (n : ℕ) :
    ‖((C.amplitude hτ hw hc).op.toLinearMap ^ n) (C.baseVec hτ)‖ ^ 2 =
      ∫ z, ‖(C.T τ S w)^[n] (C.base τ) z‖ ^ 2 ∂dz Γ := by
  rw [C.op_pow_baseVec hτ hw hc hS hz, norm_sq_asL2]
  rfl

theorem negative_of_operator_bound {p : G d → ℝ≥0∞} (hd : 3 ≤ d) (hLaw : Law Γ S p)
    (hw : Continuous w) (hc : HasCompactSupport w) (hS : ∀ g ∈ S, g ∈ Γ)
    (hz : ∀ g ∈ Γ, g ∉ S → w g = 0) (hp : ∀ g, (p g).toReal = w g) {M : ℝ}
    (hb : ∀ n : ℕ, ‖((C.amplitude (continuous_tilt 0) hw hc).op.toLinearMap ^ n)
      (C.baseVec (continuous_tilt 0))‖ ≤ M) : ¬ Question := by
  refine C.negative_of_lifted_bound hd hLaw (M := M ^ 2) fun n => ?_
  simp only [hp]
  rw [← C.norm_sq_op_pow (continuous_tilt 0) hw hc hS hz n]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb n) _

end KLP.Haar.Cutoffs
