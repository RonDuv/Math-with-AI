import Lengths.CurvPullback

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv
open scoped Cached

/-! First and second derivatives in coordinate changes. -/

theorem deriv_pair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : V → V →L[ℝ] V →L[ℝ] F} {x y : V → V} {p : V}
    (hb : DifferentiableAt ℝ b p) (hx : DifferentiableAt ℝ x p)
    (hy : DifferentiableAt ℝ y p) (z : V) :
    fderiv ℝ (fun q => b q (x q) (y q)) p z =
      fderiv ℝ b p z (x p) (y p) + b p (fderiv ℝ x p z) (y p) +
        b p (x p) (fderiv ℝ y p z) := by
  rw [fderiv_clm_apply (hb.clm_apply hx) hy, fderiv_clm_apply hb hx]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ac_rfl

theorem deriv_transformed {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : V → V →L[ℝ] V →L[ℝ] F} {f : V → V} {p : V}
    (hb : DifferentiableAt ℝ b (f p)) (hf : DifferentiableAt ℝ f p)
    (hd : DifferentiableAt ℝ (fderiv ℝ f) p) (z u v : V) :
    fderiv ℝ (fun q => b (f q) (fderiv ℝ f q u) (fderiv ℝ f q v)) p z =
      fderiv ℝ b (f p) (fderiv ℝ f p z) (fderiv ℝ f p u) (fderiv ℝ f p v) +
      b (f p) (fderiv ℝ (fderiv ℝ f) p z u) (fderiv ℝ f p v) +
      b (f p) (fderiv ℝ f p u) (fderiv ℝ (fderiv ℝ f) p z v) := by
  have h (w : V) : DifferentiableAt ℝ (fun q => fderiv ℝ f q w) p :=
    hd.clm_apply (differentiableAt_const w)
  have e := deriv_pair (hb.comp p hf) (h u) (h v) z
  rw [fderiv_comp p hb hf, deriv_fixed hd, deriv_fixed hd] at e
  exact e

theorem c1_pullback {g : Field} {f : V → V} {p : V} (hg : ContDiffAt ℝ ∞ g (f p))
    (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (pullback g f) p := by
  refine smoothAt_clm.mpr fun u => smoothAt_clm.mpr fun v => ?_
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have h : ∀ u, ContDiffAt ℝ 1 (fun q => fderiv ℝ f q u) p :=
    fun _ => hd.clm_apply contDiffAt_const
  have hcomp : ContDiffAt ℝ 1 (g ∘ f) p :=
    (hg.of_le (by simp)).comp p (hf.of_le (by norm_num))
  exact (hcomp.clm_apply (h u)).clm_apply (h v)

theorem deriv_pullback {g : Field} {f : V → V} {p : V} (hg : ContDiffAt ℝ ∞ g (f p))
    (hf : ContDiffAt ℝ 2 f p) (z u v : V) :
    fderiv ℝ (pullback g f) p z u v =
      fderiv ℝ g (f p) (fderiv ℝ f p z) (fderiv ℝ f p u) (fderiv ℝ f p v) +
      g (f p) (fderiv ℝ (fderiv ℝ f) p z u) (fderiv ℝ f p v) +
      g (f p) (fderiv ℝ f p u) (fderiv ℝ (fderiv ℝ f) p z v) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  rw [← deriv_bilin ((c1_pullback hg hf).differentiableAt one_ne_zero)]
  exact deriv_transformed (diffAt_of_smooth hg) (hf.differentiableAt (by norm_num))
    (hd.differentiableAt one_ne_zero) z u v



theorem koszul_pullback {g : Field} (hg : SmoothMetric g) {f : V → V} {p : V}
    (hf : ContDiffAt ℝ 2 f p) (u v w : V) :
    koszul (fderiv ℝ (pullback g f) p) u v w =
      koszul (fderiv ℝ g (f p)) (fderiv ℝ f p u) (fderiv ℝ f p v) (fderiv ℝ f p w) +
      g (f p) (fderiv ℝ (fderiv ℝ f) p u v) (fderiv ℝ f p w) := by
  have h₂ := hf.isSymmSndFDerivAt (by simp)
  rw [koszul_apply, koszul_apply, deriv_pullback hg.smooth.contDiffAt hf,
    deriv_pullback hg.smooth.contDiffAt hf, deriv_pullback hg.smooth.contDiffAt hf,
    h₂ v u, h₂ w u, h₂ w v,
    hg.symm (f p) (fderiv ℝ f p v) (fderiv ℝ (fderiv ℝ f) p u w)]
  ring

theorem connection_pullback {g : Field} (hg : SmoothMetric g) {f : V → V} {p : V}
    (hf : ContDiffAt ℝ 2 f p) (hi : (fderiv ℝ f p).IsInvertible) (u v : V) :
    fderiv ℝ f p (connection (pullback g f) p u v) =
      connection g (f p) (fderiv ℝ f p u) (fderiv ℝ f p v) +
        fderiv ℝ (fderiv ℝ f) p u v := by
  have hpi := (positive_pullback (hg.pos (f p)) hi).invertible
  have hgi := (hg.pos (f p)).invertible
  apply hgi.injective
  ext y
  obtain ⟨w, rfl⟩ := hi.surjective y
  rw [map_add, add_apply, lower hgi]
  change pullback g f p (connection (pullback g f) p u v) w = _
  rw [lower hpi, koszul_pullback hg hf]

end Lengths.Curv
