import KLP.Prefix.Fiber
import KLP.Haar.LiftNorm
import KLP.Haar.Hilbert

/-! Compactly supported chart representatives and their L² norms. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {A : Cutoffs Γ}

structure Chart (A : Cutoffs Γ) where
  val : G 7 → ℂ
  cont : Continuous val
  compact : HasCompactSupport val
  supp : Function.support val ⊆ pPart ⁻¹' A.U

namespace Chart

variable (X : Chart A)

def map : C(Z Γ, ℂ) := ⟨period Γ X.val, continuous_period Γ X.cont X.compact⟩

theorem map_eval {x : G 7} (hx : pPart x ∈ A.U) :
    X.map (invProj Γ x) = X.val x :=
  period_of_section Γ A.section_inj X.supp hx

def vector := asL2 Γ X.map

theorem cont_sq : Continuous (fun x => ‖X.val x‖^2) := X.cont.norm.pow 2

theorem compact_sq : HasCompactSupport (fun x => ‖X.val x‖^2) := by
  refine HasCompactSupport.of_support_subset_isCompact X.compact ?_
  intro x hx
  exact subset_tsupport _ (fun h => hx (by simp [h]))

def fiberSq (k : K) := ∫ u : P, ‖X.val (k.val * u.val)‖ ^ 2 ∂rightP 7

theorem integrable_fiber (k : K) :
    Integrable (fun u : P => ‖X.val (k.val * u.val)‖ ^ 2) (rightP 7) :=
  (continuous_fibre X.cont_sq k).integrable_of_hasCompactSupport (compact_fibre X.compact_sq k)

theorem continuous_fiberSq : Continuous X.fiberSq :=
  continuous_fibre_integral X.cont_sq X.compact_sq

theorem norm_sq : ‖X.vector‖^2 = (covol Γ)⁻¹ * ∫ k, X.fiberSq k ∂rotationHaar 7 := by
  have he : (fun z => ‖X.map z‖^2) = period Γ (fun x => ‖X.val x‖^2) :=
    funext fun z => period_apply_section A.section_inj X.supp
      (r := fun x => ‖x‖^2) (by simp) z
  rw [vector, norm_sq_asL2, he, integral_period_kp Γ X.cont_sq X.compact_sq, smul_eq_mul]
  rfl

theorem sum_norm_sq (J : Finset Cell) (F : Cell → Chart A) :
    ∑ B ∈ J, ‖(F B).vector‖^2 =
      (covol Γ)⁻¹ * ∫ k, ∑ B ∈ J, (F B).fiberSq k ∂rotationHaar 7 := by
  rw [integral_finsetSum J (fun B _ => integrable_rotation (F B).continuous_fiberSq),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => (F B).norm_sq

end Chart
end KLP.Prefix
