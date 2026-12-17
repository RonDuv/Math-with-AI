import Lengths.CurvTransport
import Lengths.TubeInverse

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Set
namespace Lengths.Hyp.Tube
open scoped Lengths.Curv.Cached
open Lengths.Curv (pullback jet)

/-! Directional second derivatives with full control of both applications. -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem diff_near {g : E → F} {p : E} (hg : ContDiffAt ℝ ∞ g p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g q := by
  have h₁ : ContDiffAt ℝ 1 g p := hg.of_le (by simp)
  exact (h₁.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero

theorem deriv_comp {f : V → E} {g : E → F} {p : V}
    (hg : DifferentiableAt ℝ g (f p)) (hf : DifferentiableAt ℝ f p) (v : V) :
    fderiv ℝ (g ∘ f) p v = fderiv ℝ g (f p) (fderiv ℝ f p v) := by
  rw [fderiv_comp p hg hf, ContinuousLinearMap.comp_apply]

theorem second_comp {f : V → E} {g : E → F} {p : V}
    (hg : ContDiffAt ℝ ∞ g (f p)) (hf : ContDiffAt ℝ ∞ f p) (u v : V) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) p u v =
      fderiv ℝ g (f p) (fderiv ℝ (fderiv ℝ f) p u v) +
        fderiv ℝ (fderiv ℝ g) (f p) (fderiv ℝ f p u) (fderiv ℝ f p v) := by
  have h : (fun q => fderiv ℝ (g ∘ f) q v) =ᶠ[𝓝 p]
      (fun q => (fderiv ℝ g ∘ f) q (fderiv ℝ f q v)) := by
    filter_upwards [diff_near hf, hf.continuousAt.eventually (diff_near hg)] with q hq hq'
    exact deriv_comp hq' hq v
  have hd := Curv.diffAt_of_smooth hf
  have hd₁ := Curv.diffAt_of_smooth (Curv.smoothAt_deriv hf)
  have hd₂ := Curv.diffAt_of_smooth (Curv.smoothAt_deriv hg)
  have hd₃ := Curv.diffAt_of_smooth (Curv.smoothAt_deriv (hg.comp p hf))
  rw [← Curv.deriv_fixed hd₃ u v, h.fderiv_eq,
    fderiv_clm_apply (hd₂.comp p hd) (hd₁.clm_apply (differentiableAt_const v))]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Curv.deriv_fixed hd₁, deriv_comp hd₂ hd, Function.comp_apply]

theorem eval_zero {c : V → E →L[ℝ] F} {a : V → E} {p : V}
    (hc : ContDiffAt ℝ ∞ c p) (ha : ContDiffAt ℝ ∞ a p)
    (hz : c p = 0) (hd : fderiv ℝ c p = 0) :
    fderiv ℝ (fun q => c q (a q)) p = 0 := by
  rw [fderiv_clm_apply (Curv.diffAt_of_smooth hc) (Curv.diffAt_of_smooth ha), hz, hd]
  ext x
  simp

theorem second_eval_zero {c : V → E →L[ℝ] F} {a : V → E} {p : V}
    (hc : ContDiffAt ℝ ∞ c p) (ha : ContDiffAt ℝ ∞ a p)
    (hz : c p = 0) (hd : fderiv ℝ c p = 0) (u v : V) :
    fderiv ℝ (fderiv ℝ (fun q => c q (a q))) p u v =
      fderiv ℝ (fderiv ℝ c) p u v (a p) := by
  have he : (fun q => fderiv ℝ (fun z => c z (a z)) q v) =ᶠ[𝓝 p]
      (fun q => c q (fderiv ℝ a q v) + fderiv ℝ c q v (a q)) := by
    filter_upwards [diff_near hc, diff_near ha] with q hq hq'
    rw [fderiv_clm_apply hq hq']
    rfl
  have dc := Curv.diffAt_of_smooth hc
  have da := Curv.diffAt_of_smooth ha
  have dc' := Curv.diffAt_of_smooth (Curv.smoothAt_deriv hc)
  have da' := Curv.diffAt_of_smooth (Curv.smoothAt_deriv ha)
  have hd₁ : DifferentiableAt ℝ (fun q => c q (fderiv ℝ a q v)) p :=
    dc.clm_apply (da'.clm_apply (differentiableAt_const v))
  have hd₂ : DifferentiableAt ℝ (fun q => fderiv ℝ c q v (a q)) p :=
    (dc'.clm_apply (differentiableAt_const v)).clm_apply da
  have hd₃ := Curv.diffAt_of_smooth (Curv.smoothAt_deriv (hc.clm_apply ha))
  rw [← Curv.deriv_fixed hd₃ u v, he.fderiv_eq, fderiv_fun_add hd₁ hd₂,
    fderiv_clm_apply dc (da'.clm_apply (differentiableAt_const v)),
    fderiv_clm_apply (dc'.clm_apply (differentiableAt_const v)) da]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Curv.deriv_fixed dc', hz, hd, zero_apply, zero_add, add_zero]

theorem deriv_pullback_zero {h : Curv.Field} {f : V → V} {p : V}
    (hh : ContDiffAt ℝ ∞ h (f p)) (hf : ContDiffAt ℝ ∞ f p)
    (hz : h (f p) = 0) (hd : fderiv ℝ h (f p) = 0) :
    pullback h f p = 0 ∧ fderiv ℝ (pullback h f) p = 0 := by
  constructor
  · ext v w
    simp only [Curv.pullback_apply, hz, zero_apply]
  · ext z v w
    rw [Curv.deriv_pullback hh (hf.of_le (by simp)), hz, hd]
    simp

theorem second_pullback_zero {h : Curv.Field} {f : V → V} {p : V}
    (hh : ContDiffAt ℝ ∞ h (f p)) (hf : ContDiffAt ℝ ∞ f p)
    (hz : h (f p) = 0) (hd : fderiv ℝ h (f p) = 0) (u v w z : V) :
    fderiv ℝ (fderiv ℝ (pullback h f)) p u v w z =
      fderiv ℝ (fderiv ℝ h) (f p) (fderiv ℝ f p u) (fderiv ℝ f p v)
        (fderiv ℝ f p w) (fderiv ℝ f p z) := by
  have he : fderiv ℝ (h ∘ f) p = 0 := by
    rw [fderiv_comp p (Curv.diffAt_of_smooth hh) (Curv.diffAt_of_smooth hf), hd]
    ext
    rfl
  have hc := hh.comp p hf
  have hv (a : V) : ContDiffAt ℝ ∞ (fun q => fderiv ℝ f q a) p :=
    (Curv.smoothAt_deriv hf).clm_apply contDiffAt_const
  have h₁ := hc.clm_apply (hv w)
  have h₀ : (h ∘ f) p (fderiv ℝ f p w) = 0 := by rw [Function.comp_apply, hz, zero_apply]
  have hd₁ := eval_zero hc (hv w) hz he
  have h₂ := second_eval_zero h₁ (hv z) h₀ hd₁ u v
  rw [second_eval_zero hc (hv w) hz he, second_comp hh hf, hd, zero_apply, zero_add] at h₂
  have dh := Curv.smoothAt_pullback hh hf
  have d := Curv.diffAt_of_smooth dh
  have d' := Curv.diffAt_of_smooth (Curv.smoothAt_deriv dh)
  rw [← Curv.deriv_fixed d' u v, ← Curv.deriv_bilin (d'.clm_apply (differentiableAt_const v))]
  have eg : (fun q => fderiv ℝ (fun y => pullback h f y w z) q v) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ (pullback h f) q v w z) :=
    (diff_near dh).mono fun q hq => Curv.deriv_bilin hq v w z
  rw [← eg.fderiv_eq, Curv.deriv_fixed (Curv.diffAt_of_smooth
    (Curv.smoothAt_deriv ((dh.clm_apply contDiffAt_const).clm_apply contDiffAt_const)))]
  exact h₂

end Lengths.Hyp.Tube

