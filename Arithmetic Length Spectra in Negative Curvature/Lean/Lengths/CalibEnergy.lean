import Lengths.CalibJet

/-!
# The dual quadratic form along a curve of metrics

The derivative of the inverse is obtained by differentiating G q = a,
which keeps all formulas at the level of vectors and covectors. The
second derivative at a centered hyperbolic line is then dualSecond.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
namespace Lengths.Calib
open Hyp
open Curv (Cov Form SmoothMetric jet diffAt_of_smooth smoothAt_deriv)
open scoped Curv.Cached

def dual (G : ℝ → Form) (a : Cov) (s : ℝ) : V := (G s).inverse a

def energy (G : ℝ → Form) (a : Cov) (s : ℝ) : ℝ := a (dual G a s)

section Curve

variable {G : ℝ → Form} {s : ℝ}

theorem dual_diffAt (hd : DifferentiableAt ℝ G s) (hi : (G s).IsInvertible) (a : Cov) :
    DifferentiableAt ℝ (dual G a) s :=
  ((diffAt_of_smooth hi.contDiffAt_map_inverse).comp s hd).clm_apply
    (differentiableAt_const a)

theorem energy_diffAt (hd : DifferentiableAt ℝ G s) (hi : (G s).IsInvertible) (a : Cov) :
    DifferentiableAt ℝ (energy G a) s :=
  a.differentiableAt.comp s (dual_diffAt hd hi a)

theorem deriv_dual_aux (hd : DifferentiableAt ℝ G s) (hi : ∀ r, (G r).IsInvertible)
    (a : Cov) : G s (deriv (dual G a) s) = -(deriv G s (dual G a s)) := by
  have he : (fun r => G r (dual G a r)) = fun _ => a :=
    funext fun r => (hi r).self_apply_inverse a
  have h := congrArg (fun k : ℝ → Cov => deriv k s) he
  rw [deriv_clm_apply hd (dual_diffAt hd (hi s) a), deriv_const] at h
  exact eq_neg_of_add_eq_zero_right h

theorem deriv_dual (hd : DifferentiableAt ℝ G s) (hi : ∀ r, (G r).IsInvertible) (a : Cov) :
    deriv (dual G a) s = -((G s).inverse (deriv G s (dual G a s))) := by
  apply (hi s).injective
  rw [deriv_dual_aux hd hi, map_neg, (hi s).self_apply_inverse]

theorem deriv_energy (hd : DifferentiableAt ℝ G s) (hi : ∀ r, (G r).IsInvertible)
    (hs : ∀ u v, G s u v = G s v u) (a : Cov) :
    deriv (energy G a) s = -(deriv G s (dual G a s) (dual G a s)) := by
  have e : G s (dual G a s) = a := (hi s).self_apply_inverse a
  have e' := a.hasFDerivAt.comp_hasDerivAt s (dual_diffAt hd (hi s) a).hasDerivAt
  change HasDerivAt (energy G a) _ s at e'
  rw [e'.deriv]
  calc
    a (deriv (dual G a) s) = G s (dual G a s) (deriv (dual G a) s) := by rw [e]
    _ = _ := by rw [hs, deriv_dual_aux hd hi, neg_apply]

theorem deriv_symm_form (hd : DifferentiableAt ℝ G s) (hs : ∀ r u v, G r u v = G r v u)
    (u v : V) : deriv G s u v = deriv G s v u := by
  change fderiv ℝ G s 1 u v = fderiv ℝ G s 1 v u
  rw [← Curv.deriv_bilin hd, ← Curv.deriv_bilin hd 1 v u]
  exact congrArg (fun f : ℝ → ℝ => fderiv ℝ f s 1) (funext fun r => hs r u v)

theorem energy_second (hc : ContDiff ℝ ∞ G) (hi : ∀ r, (G r).IsInvertible)
    (hs : ∀ r u v, G r u v = G r v u) (a : Cov) (s : ℝ) :
    HasDerivAt (deriv (energy G a))
      (2 * deriv G s (dual G a s) ((G s).inverse (deriv G s (dual G a s))) -
        deriv (deriv G) s (dual G a s) (dual G a s)) s := by
  have hd : Differentiable ℝ G := hc.differentiable (by simp)
  have he : deriv (energy G a) = fun r => -(deriv G r (dual G a r) (dual G a r)) :=
    funext fun r => deriv_energy (hd r) hi (hs r) a
  rw [he]
  have hq := (dual_diffAt (hd s) (hi s) a).hasDerivAt
  have h := (((dvelocity (hc.contDiffAt (x := s))).hasDerivAt.clm_apply hq).clm_apply hq).neg
  rw [add_apply, deriv_dual (hd s) hi, map_neg, neg_apply, map_neg,
    deriv_symm_form (hd s) hs ((G s).inverse _)] at h
  convert h using 1
  ring

end Curve

section Centered

variable {g : Curv.Field} {x : ℝ → V} {w n b : V}

theorem metric_second_centered (hg : SmoothMetric g) (hx : ContDiff ℝ ∞ x)
    (h0 : x 0 = 0) (h1 : deriv x 0 = w) (h2 : deriv (deriv x) 0 = 0) :
    deriv (deriv (g ∘ x)) 0 = fderiv ℝ (fderiv ℝ g) 0 w w := by
  have hd := diffAt_of_smooth (smoothAt_deriv (hg.smooth.contDiffAt (x := x 0)))
  have hx' : Differentiable ℝ x := hx.differentiable (by simp)
  have he : deriv (g ∘ x) = fun s => (fderiv ℝ g ∘ x) s (deriv x s) :=
    funext fun s => fderiv_comp_deriv s (diffAt_of_smooth hg.smooth.contDiffAt) (hx' s)
  rw [he, deriv_clm_apply (hd.comp 0 (hx' 0)) (dvelocity hx.contDiffAt),
    fderiv_comp_deriv 0 hd (hx' 0), h0, h1, h2, map_zero, add_zero]

theorem centered_energy_second (hg : SmoothMetric g) (hx : ContDiff ℝ ∞ x)
    (h0 : x 0 = 0) (h1 : deriv x 0 = w) (h2 : deriv (deriv x) 0 = 0) (n : V) :
    HasDerivAt (deriv (energy (g ∘ x) (dotL n))) (dualSecond (jet g 0) w n) 0 := by
  have h := energy_second (hg.smooth.comp hx) (fun s => (hg.pos _).invertible)
    (fun s => hg.symm _) (dotL n) 0
  rw [metric_second_centered hg hx h0 h1 h2,
    fderiv_comp_deriv 0 (diffAt_of_smooth hg.smooth.contDiffAt) (diffAt_of_smooth hx.contDiffAt),
    dual, Function.comp_apply, h0, h1] at h
  exact h

theorem Center.energy_zero (h : Center g n b) (hg : SmoothMetric g) (h0 : x 0 = 0) :
    energy (g ∘ x) (dotL n) 0 = 1 := by
  obtain ⟨T, hu, hn, -⟩ := h
  rw [energy, dual, Function.comp_apply, h0, hn, (hg.pos _).invertible.inverse_apply_self, hu]

theorem Center.energy_deriv_zero (h : Center g n b) (hg : SmoothMetric g)
    (hx : ContDiff ℝ ∞ x) (h0 : x 0 = 0) (h1 : deriv x 0 = w) :
    deriv (energy (g ∘ x) (dotL n)) 0 = -(2 * (w ⬝ᵥ b)) := by
  obtain ⟨T, hu, hn, hb⟩ := h
  rw [deriv_energy (diffAt_of_smooth (hg.smooth.comp hx).contDiffAt)
    (fun s => (hg.pos _).invertible) (hg.symm _),
    fderiv_comp_deriv 0 (diffAt_of_smooth hg.smooth.contDiffAt) (diffAt_of_smooth hx.contDiffAt),
    dual, Function.comp_apply, h0, h1, hn, (hg.pos _).invertible.inverse_apply_self,
    dotProduct_comm, hb]
  ring

end Centered

end Lengths.Calib
