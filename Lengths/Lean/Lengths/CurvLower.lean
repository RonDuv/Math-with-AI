import Lengths.CurvCovariance

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
open Filter Topology
namespace Lengths.Curv
open scoped Cached

/-! Curvature with the last index lowered, as a function of one two-jet. -/

/-- Gram determinant in the metric at the point. -/
def area (b : Form) (u v : V) : ℝ := b u u * b v v - b u v ^ 2

/-- This ordering of the four terms makes the shear cancellation algebraic. -/
def secondPart (h : DDForm) (u v : V) : ℝ :=
  (1/2 : ℝ) * (h u v v u + h v u u v - h u u v v - h v v u u)

def firstPart (b : Form) (c : Christ) (u v : V) : ℝ :=
  b (c u v) (c v u) - b (c u u) (c v v)

def numerator (j : Jet) (u v : V) : ℝ :=
  secondPart j.2.2 u v + firstPart j.1 (raise j.1 j.2.1) u v

private def atTriple (a b c : V) : DForm →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ c).comp
    ((ContinuousLinearMap.apply ℝ Cov b).comp (ContinuousLinearMap.apply ℝ Form a))

theorem deriv_koszul {d : V → DForm} {p : V} (hd : DifferentiableAt ℝ d p)
    (z u v w : V) :
    fderiv ℝ (fun q => koszul (d q) u v w) p z = koszul (fderiv ℝ d p z) u v w := by
  let l : DForm →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (atTriple u v w + atTriple v u w - atTriple w u v)
  exact congrArg (fun a : V →L[ℝ] ℝ => a z) (l.fderiv_comp_left hd)



theorem deriv_lower {g : Field} {p : V} (hg : ContDiffAt ℝ ∞ g p)
    (hi : (g p).IsInvertible) (a b c d : V) :
    fderiv ℝ g p a (connection g p b c) d + g p (fderiv ℝ (connection g) p a b c) d =
      koszul (fderiv ℝ (fderiv ℝ g) p a) b c d := by
  have he : (fun q => g q (connection g q b c) d) =ᶠ[𝓝 p]
      (fun q => koszul (fderiv ℝ g q) b c d) := by
    filter_upwards [hg.continuousAt.eventually hi.eventually_nhds] with q hq
    exact lower hq b c d
  have dc := diffAt_of_smooth (smoothAt_connection hg hi)
  have dc' : DifferentiableAt ℝ (fun q => connection g q b c) p :=
    (dc.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  have e := deriv_pair (diffAt_of_smooth hg) dc' (differentiableAt_const d) a
  rw [he.fderiv_eq, deriv_koszul (diffAt_of_smooth (smoothAt_deriv hg)), deriv_bilin dc] at e
  simpa only [fderiv_const_apply, zero_apply, map_zero, add_zero] using e.symm

private theorem lower_second {g : Field} (hs : Symmetric g) {p : V}
    (hg : ContDiffAt ℝ ∞ g p) (hi : (g p).IsInvertible) (a b c d : V) :
    g p (fderiv ℝ (connection g) p a b c) d + g p (connection g p a (connection g p b c)) d =
      koszul (fderiv ℝ (fderiv ℝ g) p a) b c d -
        g p (connection g p b c) (connection g p a d) := by
  have e := deriv_lower hg hi a b c d
  rw [compatible hs (diffAt_of_smooth hg) hi] at e
  linarith only [e]

theorem numerator_eq {g : Field} (hs : Symmetric g) {p : V}
    (hg : ContDiffAt ℝ ∞ g p) (hi : (g p).IsInvertible) (u v : V) :
    g p (tensor g p u v v) u = numerator (jet g p) u v := by
  have h₂ := hg.isSymmSndFDerivAt (by simp)
  have hu := lower_second hs hg hi u v v u
  have hv := lower_second hs hg hi v u v u
  rw [koszul_apply, hs p (connection g p v v) (connection g p u u)] at hu
  rw [koszul_apply, h₂ v u] at hv
  change _ = secondPart (fderiv ℝ (fderiv ℝ g) p) u v +
    firstPart (g p) (connection g p) u v
  simp only [tensor, secondPart, firstPart, map_add, map_sub, add_apply, sub_apply, h₂ v u]
  linarith only [hu, hv]

end Lengths.Curv
