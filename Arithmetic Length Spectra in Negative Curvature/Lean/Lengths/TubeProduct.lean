import Lengths.TubeSecond

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology Set
namespace Lengths.Hyp.Tube
open scoped Lengths.Curv.Cached
open Lengths.Curv (pullback jet)

/-! Norm estimates for the two derivatives of a product and a composition. -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Bounds (f : V → E) (p : V) (a b c : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f p
  value : ‖f p‖ ≤ a
  first : ‖fderiv ℝ f p‖ ≤ b
  second : ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ c

theorem on_unit {f : E →L[ℝ] F} {a : ℝ} (hf : ‖f‖ ≤ a) {x : E} (hx : ‖x‖ = 1) :
    ‖f x‖ ≤ a := (f.le_of_opNorm_le hf x).trans (by rw [hx, mul_one])

theorem smul_bound {a b r : ℝ} {y : E} (ha : ‖r‖ ≤ a) (hb : ‖y‖ ≤ b) :
    ‖r • y‖ ≤ a*b := by
  rw [norm_smul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem plus_bound {a b : ℝ} {x y : E} (ha : ‖x‖ ≤ a) (hb : ‖y‖ ≤ b) :
    ‖x + y‖ ≤ a + b := (norm_add_le x y).trans (add_le_add ha hb)

theorem second_product {f : V → ℝ} {g : V → E} {p : V}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (u v : V) :
    fderiv ℝ (fderiv ℝ (fun x => f x • g x)) p u v =
    (f p • fderiv ℝ (fderiv ℝ g) p u v + fderiv ℝ f p u • fderiv ℝ g p v) +
    (fderiv ℝ f p v • fderiv ℝ g p u + fderiv ℝ (fderiv ℝ f) p u v • g p) := by
  have he : (fun q => fderiv ℝ (fun x => f x • g x) q v) =ᶠ[𝓝 p]
      (fun q => f q • fderiv ℝ g q v + fderiv ℝ f q v • g q) := by
    filter_upwards [diff_near hf, diff_near hg] with q hq hq'
    rw [fderiv_fun_smul hq hq']
    rfl
  have df := Curv.diffAt_of_smooth hf
  have dg := Curv.diffAt_of_smooth hg
  have df' := Curv.diffAt_of_smooth (Curv.smoothAt_deriv hf)
  have dg' := Curv.diffAt_of_smooth (Curv.smoothAt_deriv hg)
  have dfv := df'.clm_apply (differentiableAt_const v)
  have dgv := dg'.clm_apply (differentiableAt_const v)
  have ha : DifferentiableAt ℝ (fun q => f q • fderiv ℝ g q v) p := df.smul dgv
  have hb : DifferentiableAt ℝ (fun q => fderiv ℝ f q v • g q) p := dfv.smul dg
  have hpr : ContDiffAt ℝ ∞ (fun q => f q • g q) p := hf.smul hg
  rw [← Curv.deriv_fixed (Curv.diffAt_of_smooth (Curv.smoothAt_deriv hpr)) u v,
    he.fderiv_eq, fderiv_fun_add ha hb, fderiv_fun_smul df dgv, fderiv_fun_smul dfv dg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Curv.deriv_fixed df', Curv.deriv_fixed dg']

theorem Bounds.smul {f : V → ℝ} {g : V → E} {p : V} {a b c d e l : ℝ}
    (hf : Bounds f p a b c) (hg : Bounds g p d e l) :
    Bounds (fun x => f x • g x) p (a*d) (a*e + b*d) ((a*l + b*e) + (b*e + c*d)) := by
  have ha := (norm_nonneg _).trans hf.value
  have hb := (norm_nonneg _).trans hf.first
  have hc := (norm_nonneg _).trans hf.second
  have hd := (norm_nonneg _).trans hg.value
  have he := (norm_nonneg _).trans hg.first
  have hl := (norm_nonneg (fderiv ℝ (fderiv ℝ g) p)).trans hg.second
  refine ⟨hf.smooth.smul hg.smooth, smul_bound hf.value hg.value, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    rw [fderiv_fun_smul (Curv.diffAt_of_smooth hf.smooth) (Curv.diffAt_of_smooth hg.smooth),
        add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    exact plus_bound (smul_bound hf.value (on_unit hg.first hu))
      (smul_bound (on_unit hf.first hu) hg.value)
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    rw [second_product hf.smooth hg.smooth]
    exact plus_bound
      (plus_bound (smul_bound hf.value (on_unit (on_unit hg.second hu) hv))
        (smul_bound (on_unit hf.first hu) (on_unit hg.first hv)))
      (plus_bound (smul_bound (on_unit hf.first hv) (on_unit hg.first hu))
        (smul_bound (on_unit (on_unit hf.second hu) hv) hg.value))

theorem Bounds.comp {f : V → V} {g : V → E} {p : V} {a b c d e : ℝ}
    (hg : Bounds g (f p) a b c) (hf : ContDiffAt ℝ ∞ f p)
    (h₁ : ‖fderiv ℝ f p‖ ≤ d) (h₂ : ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ e) :
    Bounds (g ∘ f) p a (b*d) (b*e + c*d*d) := by
  have hb := (norm_nonneg _).trans hg.first
  have hc := (norm_nonneg (fderiv ℝ (fderiv ℝ g) (f p))).trans hg.second
  have hd := (norm_nonneg _).trans h₁
  have he := (norm_nonneg _).trans h₂
  refine ⟨hg.smooth.comp p hf, hg.value, ?_, ?_⟩
  · rw [fderiv_comp p (Curv.diffAt_of_smooth hg.smooth) (Curv.diffAt_of_smooth hf)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hg.first h₁
      (norm_nonneg _) hb)
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    rw [second_comp hg.smooth hf]
    apply plus_bound
    · exact ContinuousLinearMap.le_of_opNorm_le_of_le _ hg.first (on_unit (on_unit h₂ hu) hv)
    · exact ContinuousLinearMap.le_of_opNorm_le_of_le _
        (ContinuousLinearMap.le_of_opNorm_le_of_le _ hg.second (on_unit h₁ hu))
        (on_unit h₁ hv)

end Lengths.Hyp.Tube

