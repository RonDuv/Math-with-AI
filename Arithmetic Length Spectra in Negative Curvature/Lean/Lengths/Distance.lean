import Lengths.DistanceTopology

/-!
# Isometries and calibrated lines in a global chart

An equivalence preserving the metric tensor preserves lengths and the
infimum used by the metric. A scalar calibration is integrated separately
on every arc to give a global lower bound for distance.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace Lengths.ChartMetric
variable {n : ℕ} (M : ChartMetric n)

section Isometries
variable {F : Vec n → Vec n} (hf : ContDiff ℝ 1 F)
  (hg : ∀ x u v, M.g (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) = M.g x u v)

include hf hg

theorem length_comp {γ : ℝ → Vec n} (hc : ContDiff ℝ 1 γ) :
    M.length (F ∘ γ) = M.length γ := by
  have h (t : ℝ) :
      M.speed ((F ∘ γ) t) (deriv (F ∘ γ) t) = M.speed (γ t) (deriv γ t) := by
    rw [fderiv_comp_deriv t (hf.differentiable one_ne_zero _)
      (hc.differentiable one_ne_zero _), Function.comp_apply]
    exact congrArg Real.sqrt (hg _ _ _)
  exact congrArg (fun s : ℝ → ℝ => ∫ t in (0 : ℝ)..1, s t) (funext h)

theorem broken_map {c : Vec n → Vec n → Vec n → Vec n} {x y : M.Point} {r : ℝ}
    (h : Broken (M.atlas c) x y r) :
    Broken (M.atlas c) (M.point (F x.coord)) (M.point (F y.coord)) r := by
  induction h with
  | trivial => exact .trivial _
  | step _ ha ih =>
    obtain ⟨γ, hγ, rfl, rfl, rfl⟩ := (M.arc_iff c _ _ _).mp ha
    exact .step ih ((M.arc_iff c _ _ _).mpr
      ⟨F ∘ γ, hf.comp hγ, rfl, rfl, (M.length_comp hf hg hγ).symm⟩)

theorem dist_map_le (x y : Vec n) :
    dist (M.point (F x)) (M.point (F y)) ≤ dist (M.point x) (M.point y) :=
  M.le_rawDist fun _ h => M.rawDist_le (M.broken_map hf hg h)

end Isometries

theorem inverse_preserves (e : Vec n ≃ Vec n)
    (hf : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm)
    (hg : ∀ x u v, M.g (e x) (fderiv ℝ e x u) (fderiv ℝ e x v) = M.g x u v) :
    ∀ x u v, M.g (e.symm x) (fderiv ℝ e.symm x u) (fderiv ℝ e.symm x v) = M.g x u v := by
  have hinv (x v : Vec n) : fderiv ℝ e (e.symm x) (fderiv ℝ e.symm x v) = v := by
    have h := fderiv_comp x (f := ⇑e.symm) (g := ⇑e)
      (hf.differentiable one_ne_zero _) (hi.differentiable one_ne_zero _)
    rw [show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, fderiv_id] at h
    exact congrArg (fun L : Vec n →L[ℝ] Vec n => L v) h.symm
  intro x u v
  simpa only [e.apply_symm_apply, hinv] using
    (hg (e.symm x) (fderiv ℝ e.symm x u) (fderiv ℝ e.symm x v)).symm

/-- A global diffeomorphism preserving the tensor acts on the exact distance. -/
def iso (e : Vec n ≃ Vec n) (hf : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm)
    (hg : ∀ x u v, M.g (e x) (fderiv ℝ e x u) (fderiv ℝ e x v) = M.g x u v) :
    Iso M.Point where
  toFun x := M.point (e x.coord)
  invFun x := M.point (e.symm x.coord)
  left_inv x := by simp
  right_inv x := by simp
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    apply le_antisymm (M.dist_map_le hf hg x.coord y.coord)
    simpa only [e.symm_apply_apply, point_coord] using
      M.dist_map_le hi (M.inverse_preserves e hf hi hg) (e x.coord) (e y.coord)

@[simp] theorem iso_apply (e : Vec n ≃ Vec n) (hf : ContDiff ℝ 1 e)
    (hi : ContDiff ℝ 1 e.symm)
    (hg : ∀ x u v, M.g (e x) (fderiv ℝ e x u) (fderiv ℝ e x v) = M.g x u v)
    (x : M.Point) : M.iso e hf hi hg x = M.point (e x.coord) := rfl

section Calibration
variable (f : Vec n → ℝ) (hf : ContDiff ℝ 1 f) (hb : ∀ x v, fderiv ℝ f x v ≤ M.speed x v)
include hf hb

theorem calibration_length {γ : ℝ → Vec n} (hc : ContDiff ℝ 1 γ) :
    f (γ 1) - f (γ 0) ≤ M.length γ := by
  have hc' := hf.comp hc
  change (f ∘ γ) 1 - (f ∘ γ) 0 ≤ _
  rw [← intervalIntegral.integral_deriv_eq_sub (fun x _ => hc'.differentiable one_ne_zero x)
    (hc'.continuous_deriv_one.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_mono_on zero_le_one
    (hc'.continuous_deriv_one.intervalIntegrable 0 1)
    ((M.continuous_curve_speed hc).intervalIntegrable 0 1)
  intro t _
  rw [fderiv_comp_deriv t (hf.differentiable one_ne_zero _) (hc.differentiable one_ne_zero _)]
  exact hb _ _

theorem calibration_broken {c : Vec n → Vec n → Vec n → Vec n} {x y : M.Point} {r : ℝ}
    (h : Broken (M.atlas c) x y r) :
    f y.coord - f x.coord ≤ r := by
  induction h with
  | trivial => simp
  | step _ ha ih =>
    obtain ⟨γ, hγ, rfl, rfl, rfl⟩ := (M.arc_iff c _ _ _).mp ha
    simp only [coord_point] at ih ⊢
    linarith only [ih, M.calibration_length f hf hb hγ]

/-- The derivative bound implies a global displacement inequality. -/
theorem calibration (x y : Vec n) : f y - f x ≤ dist (M.point x) (M.point y) :=
  M.le_rawDist fun _ h => M.calibration_broken f hf hb h

end Calibration


/-- A bound on speed on the interval between two parameters, in either order. -/
theorem dist_le_of_speed_le (γ : ℝ → Vec n) (hc : ContDiff ℝ 1 γ)
    (s t L : ℝ) (hu : ∀ u ∈ uIcc s t, M.speed (γ u) (deriv γ u) ≤ L) :
    dist (M.point (γ s)) (M.point (γ t)) ≤ |s - t| * L := by
  let a := fun u : ℝ => s + (t - s) * u
  have ha : ContDiff ℝ 1 a := contDiff_const.add (contDiff_const.mul contDiff_id)
  have da (u : ℝ) : HasDerivAt a (t - s) u := by
    simpa only [a, mul_one] using (((hasDerivAt_id' u).const_mul (t - s)).const_add s)
  have ha0 : a 0 = s := by simp [a]
  have ha1 : a 1 = t := by simp [a]
  have hline := M.dist_le_length (hc.comp ha)
  rw [Function.comp_apply, Function.comp_apply, ha0, ha1] at hline
  apply hline.trans
  apply M.length_le_of_speed_le (hc.comp ha)
  intro u h
  have hau : a u ∈ uIcc s t := by
    dsimp [a]
    rcases le_total s t with hst | hts
    · rw [uIcc_of_le hst]
      constructor <;> nlinarith [h.1, h.2]
    · rw [uIcc_of_ge hts]
      constructor <;> nlinarith [h.1, h.2]
  have hd := ((hc.differentiable one_ne_zero (a u)).hasDerivAt.scomp u (da u)).deriv
  rw [hd, Function.comp_apply, speed_smul, abs_sub_comm t s]
  exact mul_le_mul_of_nonneg_left (hu (a u) hau) (abs_nonneg _)

theorem unit_upper (γ : ℝ → Vec n) (hc : ContDiff ℝ 1 γ)
    (hu : ∀ t, M.g (γ t) (deriv γ t) (deriv γ t) ≤ 1) (s t : ℝ) :
    dist (M.point (γ s)) (M.point (γ t)) ≤ |s - t| := by
  simpa only [mul_one] using M.dist_le_of_speed_le γ hc s t 1
    (fun u _ => Real.sqrt_le_one.mpr (hu u))

/-- A line is isometric when its speed is at most one and a scalar calibration
recovers its parameter. This needs no global geodesic comparison theorem. -/
theorem calibrated_isometry (γ : ℝ → Vec n) (hc : ContDiff ℝ 1 γ)
    (hu : ∀ t, M.g (γ t) (deriv γ t) (deriv γ t) ≤ 1)
    (f : Vec n → ℝ) (hf : ContDiff ℝ 1 f)
    (hb : ∀ x v, fderiv ℝ f x v ≤ M.speed x v)
    (hfg : ∀ t, f (γ t) = t) :
    Isometry (fun t => M.point (γ t)) := by
  apply isometry_iff_dist_eq.mpr
  intro s t
  rw [Real.dist_eq]
  refine le_antisymm (M.unit_upper γ hc hu s t) (abs_le.mpr ⟨?_, ?_⟩)
  · have h := M.calibration f hf hb (γ s) (γ t)
    rw [hfg, hfg] at h
    linarith only [h]
  · rw [dist_comm]
    simpa only [hfg] using M.calibration f hf hb (γ t) (γ s)

end Lengths.ChartMetric
end
