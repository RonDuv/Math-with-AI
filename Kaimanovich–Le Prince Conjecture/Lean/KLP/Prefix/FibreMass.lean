import KLP.Prefix.Second
import KLP.Prefix.Cap

/-! A fixed compact terminal weight and the norm of the fibre integral. -/
open KLP.Haar KLP.Exterior MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

structure Weighting (X : Type*) [TopologicalSpace X] where
  val : X → ℝ
  cont : Continuous val
  compact : HasCompactSupport val
  nonneg : ∀ x, 0 ≤ val x

namespace Weighting

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    (A : Cutoffs Γ)

def source : Weighting P := ⟨A.χ, A.continuous_χ, A.compact_χ, A.nonneg_χ⟩
def target : Weighting (G 7) := ⟨A.ξ, A.continuous_ξ, A.compact_ξ, A.nonneg_ξ⟩

variable (ψ : Weighting (G 7))

def total (k : K) := ∫ v : P, ψ.val (k.val * v.val) ∂rightP 7

theorem continuous_total : Continuous ψ.total :=
  continuous_fibre_integral ψ.cont ψ.compact

def average (F : Z Γ → ℝ) (k : K) :=
  ∫ v : P, ψ.val (k.val * v.val) * F (invProj Γ (k.val * v.val)) ∂rightP 7

theorem integrable_average {F : Z Γ → ℝ} (hF : Continuous F) (k : K) :
    Integrable (fun v : P => ψ.val (k.val * v.val) * F (invProj Γ (k.val * v.val))) (rightP 7) :=
  (continuous_fibre (ψ.cont.mul (hF.comp (continuous_invProj Γ))) k).integrable_of_hasCompactSupport
    (compact_fibre (ψ.compact.mul_right (f' := fun y => F (invProj Γ y))) k)

theorem continuous_average {F : Z Γ → ℝ} (hF : Continuous F) :
    Continuous (ψ.average F) :=
  continuous_fibre_integral (ψ.cont.mul (hF.comp (continuous_invProj Γ)))
    (ψ.compact.mul_right)

theorem average_nonneg {F : Z Γ → ℝ} (hF : ∀ z, 0 ≤ F z) (k : K) : 0 ≤ ψ.average F k :=
  integral_nonneg fun _ => mul_nonneg (ψ.nonneg _) (hF _)

theorem average_sq {F : Z Γ → ℝ} (hF : Continuous F) (k : K) :
    ψ.average F k ^ 2 ≤ ψ.total k * ψ.average (fun z => F z ^ 2) k :=
  weighted_sq (μ := rightP 7) (a := fun v => ψ.val (k.val * v.val))
    (f := fun v => F (invProj Γ (k.val * v.val))) (fun _ => ψ.nonneg _)
    ((continuous_fibre ψ.cont k).integrable_of_hasCompactSupport (compact_fibre ψ.compact _))
    (ψ.integrable_average hF _) (ψ.integrable_average (hF.pow 2) _)


theorem integral_average {F : Z Γ → ℝ} (hF : Continuous F) :
    (∫ k, ψ.average F k ∂rotationHaar 7) =
      covol Γ * ∫ z, period Γ ψ.val z * F z ∂dz Γ := by
  have he := integral_period_kp Γ (f := fun y => ψ.val y * F (invProj Γ y))
    (ψ.cont.mul (hF.comp (continuous_invProj Γ)))
    (ψ.compact.mul_right (f' := fun y => F (invProj Γ y)))
  simp only [period_mul_right, smul_eq_mul] at he
  rw [he, mul_inv_cancel_left₀ (covol_pos Γ).ne']
  rfl

variable (Γ)

theorem bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : C(Z Γ, ℂ),
      (∫ k, ψ.average (fun z => ‖F z‖) k ^ 2 ∂rotationHaar 7) ≤ C * ‖asL2 Γ F‖^2 := by
  have hψ := continuous_period Γ ψ.cont ψ.compact
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn ψ.continuous_total.continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
  have hc := covol_pos Γ
  refine ⟨max 0 B * (covol Γ * max 0 D), by positivity, fun F => ?_⟩
  have hf := F.continuous.norm
  have he (k : K) : ψ.average (fun z => ‖F z‖) k ^ 2 ≤
      max 0 B * ψ.average (fun z => ‖F z‖ ^ 2) k :=
    (ψ.average_sq hf k).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((hB k (mem_univ _)).trans (le_max_right _ _)))
      (ψ.average_nonneg (fun _ => sq_nonneg _) k))
  have hh := integral_mono (integrable_rotation ((ψ.continuous_average hf).pow 2))
    ((integrable_rotation (ψ.continuous_average (hf.pow 2))).const_mul _) he
  refine hh.trans ?_
  rw [integral_const_mul, ψ.integral_average (hf.pow 2), mul_assoc _ (_*_), mul_assoc (covol Γ)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc.le) (le_max_left _ _)
  rw [norm_sq_asL2, ← integral_const_mul]
  have hi {f : Z Γ → ℝ} (h : Continuous f) : Integrable f (dz Γ) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_mono (hi (hψ.mul (hf.pow 2))) (hi (continuous_const.mul (hf.pow 2)))
    (fun z => mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      ((hD z (mem_univ _)).trans (le_max_right _ _))) (sq_nonneg _))

end Weighting
end KLP.Prefix
