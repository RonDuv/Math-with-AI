import Lengths.DistanceBarrier
import Lengths.Hyper

/-!
# Hyperbolic hypersurfaces as barriers for the global length metric

The derivative is tested only where the defining function vanishes.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Lengths.Calib
open Hyp

def lorB : A →L[ℝ] A →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap <|
    LinearMap.toContinuousLinearMap.toLinearMap.comp <|
      LinearMap.mk₂ ℝ lor
        (fun x y z => by rw [lor_comm, lor_add, lor_comm z x, lor_comm z y])
        (fun r x y => by rw [lor_comm, lor_smul, lor_comm y x, smul_eq_mul])
        lor_add (fun r x y => lor_smul x y r)

theorem lorB_apply (x y : A) : lorB x y = lor x y := rfl

theorem lor_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → A} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun x => lor (f x) (g x)) :=
  (lorB.differentiable.comp hf).clm_apply hg

theorem lor_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → A} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun p => lor (f p) (g p)) x v =
      lor (f x) (fderiv ℝ g x v) + lor (fderiv ℝ f x v) (g x) := by
  change fderiv ℝ (fun p => (lorB ∘ f) p (g p)) x v = _
  rw [fderiv_clm_apply (lorB.differentiableAt.comp x hf) hg,
    fderiv_comp x lorB.differentiableAt hf, lorB.fderiv]
  rfl

def level (N : ℝ → A) (p : ℝ × V) := lor (pt p.2) (N p.1)

theorem diff_level {N : ℝ → A} (hN : Differentiable ℝ N) :
    Differentiable ℝ (level N) :=
  lor_diff (diff_pt.comp differentiable_snd) (hN.comp differentiable_fst)

theorem dlevel {N : ℝ → A} (hN : Differentiable ℝ N) (t : ℝ) (x v : V) (r : ℝ) :
    fderiv ℝ (level N) (t, x) (r, v) =
      r * lor (pt x) (deriv N t) + lor (tan x v) (N t) := by
  change fderiv ℝ (fun p : ℝ × V => lor ((pt ∘ Prod.snd) p) ((N ∘ Prod.fst) p)) (t,x) (r,v) = _
  rw [lor_fderiv (f := pt ∘ Prod.snd) (g := N ∘ Prod.fst)
      (diff_pt.comp differentiable_snd (t, x)) (hN.comp differentiable_fst _),
    fderiv_comp _ (diff_pt _) differentiableAt_snd,
    fderiv_comp _ (hN _) differentiableAt_fst, fderiv_snd, fderiv_fst]
  change lor (pt x) (fderiv ℝ N t r) + lor (fderiv ℝ pt x v) (N t) = _
  have hm : fderiv ℝ N t r = r • deriv N t := by
    change fderiv ℝ N t r = r • fderiv ℝ N t 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [fderiv_pt, hm, lor_smul]

theorem level_barrier (M : ChartMetric 3) {N : ℝ → A} (hN : Differentiable ℝ N)
    (ht : ∀ t x, lor (pt x) (deriv N t) ≤ -(1 / 2))
    (hx : ∀ t x, lor (pt x) (N t) = 0 → ∀ v,
      lor (tan x v) (N t) ≤ -lor (pt x) (deriv N t) * M.speed x v) :
    M.Barrier (level N) := by
  refine ⟨(diff_level hN).continuous, ?_⟩
  intro t x hzero
  refine ⟨_, (diff_level hN (t, x)).hasFDerivAt, ?_⟩
  intro v r hr
  rw [dlevel hN]
  have hp : 0 < -lor (pt x) (deriv N t) := by linarith only [ht t x]
  linarith only [hx t x hzero v, mul_lt_mul_of_pos_left hr hp]

/-- The moving hyperplane bound is a direct certificate that a line is isometric. -/
theorem level_isometry (M : ChartMetric 3) (γ : ℝ → V) (hc : ContDiff ℝ 1 γ)
    (hu : ∀ t, M.g (γ t) (deriv γ t) (deriv γ t) ≤ 1)
    (N : ℝ → A) (hN : Differentiable ℝ N)
    (hzero : ∀ t, lor (pt (γ t)) (N t) = 0)
    (ht : ∀ t x, lor (pt x) (deriv N t) ≤ -(1 / 2))
    (hx : ∀ t x, lor (pt x) (N t) = 0 → ∀ v,
      lor (tan x v) (N t) ≤ -lor (pt x) (deriv N t) * M.speed x v) :
    Isometry (fun t => M.point (γ t)) :=
  M.barrier_isometry γ hc hu (level N) (level_barrier M hN ht hx) hzero

end Lengths.Calib
