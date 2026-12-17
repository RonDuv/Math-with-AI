import Lengths.CurvCompact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv
open scoped Cached

/-! Transfer the uniform two-jet estimate into the original coordinate definition. -/

/-- A local change of coordinates at the origin, preserving the pinching margin. -/
def FrameAt (g : Field) (p : V) : Prop :=
  ∃ f : V → V, f 0 = p ∧ ContDiffAt ℝ ∞ f 0 ∧
    (fderiv ℝ f 0).IsInvertible ∧ jet (pullback g f) 0 ∈ neighborhood

theorem SmoothMetric.bounds {g : Field} (hg : SmoothMetric g)
    {p : V} (hp : FrameAt g p) (u v : V) (ha : 0 < area (g p) u v) :
    -(2^2) * area (g p) u v ≤ g p (tensor g p u v v) u ∧
      g p (tensor g p u v v) u ≤ -((1/2)^2) * area (g p) u v := by
  obtain ⟨f, rfl, hf, hi, hj⟩ := hp
  obtain ⟨u, rfl⟩ := hi.surjective u
  obtain ⟨v, rfl⟩ := hi.surjective v
  have hs := hg.symm.pullback f
  have hd := smoothAt_pullback hg.smooth.contDiffAt hf
  have hn := (positive_pullback (hg.pos (f 0)) hi).invertible
  have hb := bound_of_frames (j := jet (pullback g f) 0) (hs 0) hj u v ha
  unfold JetBound at hb
  rw [← numerator_eq hs hd hn, pullback_apply, tensor_pullback hg hf hi] at hb
  exact hb

theorem SmoothMetric.atPoint {g : Field} (hg : SmoothMetric g)
    {X : Type} (P : Patch 3 X) (hm : P.g = fun p u v => g p u v)
    (hc : P.conn = symbols g) {p : V} (hp : FrameAt g p) :
    AtPoint P (1/2) 2 p := by
  unfold AtPoint
  rw [hm, hc]
  refine ⟨hg.symBil_metric p, hg.pos p, hg.symBil_symbols p, hg.compatible p, ?_⟩
  intro u v
  rw [curvature_eq_tensor hg P hc]
  exact hg.bounds hp u v

theorem SmoothMetric.patch_smooth {g : Field} (hg : SmoothMetric g)
    {X : Type} (P : Patch 3 X) (hm : P.g = fun p u v => g p u v)
    (hc : P.conn = symbols g) (k : ℕ) (u v : V) :
    ContDiffOn ℝ k (fun p => P.g p u v) P.dom ∧
      ContDiffOn ℝ k (fun p => P.conn p u v) P.dom := by
  rw [hm, hc]
  exact ⟨(contDiff_infty.mp ((hg.smooth.clm_apply contDiff_const).clm_apply
    contDiff_const) k).contDiffOn, (contDiff_infty.mp (hg.symbols_smooth u v) k).contDiffOn⟩

end Lengths.Curv

