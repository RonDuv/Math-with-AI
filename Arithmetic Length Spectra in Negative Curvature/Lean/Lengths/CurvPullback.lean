import Lengths.CurvConnection

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv
open scoped Cached

/-! The metric jet and pullback operations in the spatial hyperboloid chart. -/

abbrev Jet := Form × DForm × DDForm

def jet (g : Field) (p : V) : Jet :=
  (g p, fderiv ℝ g p, fderiv ℝ (fderiv ℝ g) p)

def StandardJet (j : Jet) : Prop :=
  (∀ u v, j.1 u v = u ⬝ᵥ v) ∧ j.2.1 = 0 ∧
    ∀ a b u v, j.2.2 a b u v =
      - (a ⬝ᵥ u) * (b ⬝ᵥ v) - (b ⬝ᵥ u) * (a ⬝ᵥ v)

def pullback (g : Field) (f : V → V) : Field := fun p =>
  (g (f p)).bilinearComp (fderiv ℝ f p) (fderiv ℝ f p)

theorem pullback_apply (g : Field) (f : V → V) (p u v : V) :
    pullback g f p u v = g (f p) (fderiv ℝ f p u) (fderiv ℝ f p v) := rfl

theorem pullback_comp_at (g : Field) {f h : V → V} {p : V}
    (hf : DifferentiableAt ℝ f (h p)) (hh : DifferentiableAt ℝ h p) :
    pullback g (f ∘ h) p = pullback (pullback g f) h p := by
  ext u v
  simp only [pullback_apply, fderiv_comp p hf hh, ContinuousLinearMap.comp_apply,
    Function.comp_apply]

theorem pullback_comp (g : Field) {f h : V → V}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    pullback g (f ∘ h) = pullback (pullback g f) h :=
  funext fun p => pullback_comp_at g (hf (h p)) (hh p)

theorem smoothAt_pullback {g : Field} {f : V → V} {p : V}
    (hg : ContDiffAt ℝ ∞ g (f p)) (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (pullback g f) p := by
  refine smoothAt_clm.mpr fun u => smoothAt_clm.mpr fun v => ?_
  have h : ∀ u, ContDiffAt ℝ ∞ (fun x => fderiv ℝ f x u) p :=
    fun u => (smoothAt_deriv hf).clm_apply contDiffAt_const
  exact ((hg.comp p hf).clm_apply (h u)).clm_apply (h v)

theorem smooth_pullback {g : Field} {f : V → V}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pullback g f) :=
  contDiff_iff_contDiffAt.mpr fun _ => smoothAt_pullback hg.contDiffAt hf.contDiffAt

theorem Symmetric.pullback {g : Field} (hg : Symmetric g) (f : V → V) :
    Symmetric (Curv.pullback g f) :=
  fun p u v => hg (f p) (fderiv ℝ f p u) (fderiv ℝ f p v)

theorem positive_pullback {g : Field} {f : V → V} {p : V}
    (hg : Positive (g (f p))) (hi : (fderiv ℝ f p).IsInvertible) :
    Positive (pullback g f p) := by
  intro v hv
  exact hg (fderiv ℝ f p v) (fun h => hv (hi.injective (h.trans (map_zero _).symm)))

theorem jet_congr {g h : Field} {p : V} (e : g =ᶠ[𝓝 p] h) : jet g p = jet h p := by
  have e' : fderiv ℝ g =ᶠ[𝓝 p] fderiv ℝ h := e.fderiv
  exact Prod.ext e.eq_of_nhds (Prod.ext e.fderiv_eq e'.fderiv_eq)

end Lengths.Curv

