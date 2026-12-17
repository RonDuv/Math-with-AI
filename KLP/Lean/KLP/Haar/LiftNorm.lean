import KLP.Haar.LiftIntegral

/-! The lift multiplies the squared L² norm by one fixed strictly positive
constant. In particular a uniform bound on the lifted iterates is enough. -/

open Set MeasureTheory Topology
open scoped ENNReal KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} {Γ : Subgroup (G d)}

theorem period_apply_section {U : Set (G d)} (hu : InjOn (invProj Γ) U)
    {f : G d → ℂ} (hf : Function.support f ⊆ U) {r : ℂ → ℝ} (hr : r 0 = 0) (z : Z Γ) :
    r (period Γ f z) = period Γ (fun x => r (f x)) z := by
  by_cases h : ∃ x, invProj Γ x = z ∧ x ∈ U
  · obtain ⟨x, rfl, hx⟩ := h
    have hs : Function.support (fun x => r (f x)) ⊆ U := by
      intro y hy
      exact hf fun he => hy (by simp [he, hr])
    rw [period_of_section Γ hu hf hx, period_of_section Γ hu hs hx]
  · push Not at h
    have hz (x : G d) (hx : invProj Γ x = z) : f x = 0 := by
      by_contra hn
      exact h x hx (hf hn)
    rw [period_eq_zero Γ hz, hr]
    exact (period_eq_zero Γ (fun x hx => by simp [hz x hx, hr])).symm

namespace Cutoffs

variable [DiscreteTopology Γ] [CompactSpace (Z Γ)] (C : Cutoffs Γ)

def liftMass (τ : positive d →* ℂ) : ℝ :=
  (covol Γ)⁻¹ * ∫ u, ‖C.χ u‖ ^ 2 * ‖τ (u⁻¹)‖ ^ 2 ∂rightP d

theorem liftMass_pos {τ : positive d →* ℂ} (hτ : Continuous τ) : 0 < C.liftMass τ := by
  obtain ⟨p, hp⟩ : ∃ p, C.χ p ≠ 0 := by
    by_contra hn
    push Not at hn
    have he := C.integral_χ
    simp only [hn, integral_zero] at he
    exact (covol_pos Γ).ne he
  have hne : τ (p⁻¹) ≠ 0 := by
    intro h
    have ht : τ p * τ (p⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [h, mul_zero] at ht
    exact zero_ne_one ht
  have hcont : Continuous (fun u => ‖C.χ u‖ ^ 2 * ‖τ (u⁻¹)‖ ^ 2) :=
    (C.continuous_χ.norm.pow 2).mul ((hτ.comp continuous_inv).norm.pow 2)
  have hc : HasCompactSupport (fun u => ‖C.χ u‖ ^ 2 * ‖τ (u⁻¹)‖ ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact C.compact_χ
    intro u hu
    exact subset_tsupport _ fun h => hu (by simp [h])
  exact mul_pos (inv_pos.mpr (covol_pos Γ))
    (hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
      (fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))))

theorem integral_sq_J {τ : positive d →* ℂ} (hτ : Continuous τ)
    {f : rotations d → ℂ} (hf : Continuous f) :
    (∫ z, ‖C.J τ f z‖ ^ 2 ∂dz Γ) =
      C.liftMass τ * ∫ k, ‖f k‖ ^ 2 ∂rotationHaar d := by
  have he : (fun z => ‖C.J τ f z‖ ^ 2) =
      period Γ (fun x => ‖C.liftTerm τ f x‖ ^ 2) :=
    funext fun z => period_apply_section C.section_inj
      ((C.liftTerm_supported τ f).trans (preimage_mono C.support_χ))
      (r := fun x => ‖x‖ ^ 2) (by simp) z
  have hc : HasCompactSupport (fun x => ‖C.liftTerm τ f x‖ ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact (C.compact_liftTerm τ f)
    intro x hx
    exact subset_tsupport _ fun h => hx (by simp [h])
  rw [he, integral_period_kp Γ (f := fun x => ‖C.liftTerm τ f x‖ ^ 2) ((C.continuous_liftTerm hτ hf).norm.pow 2) hc]
  simp only [liftTerm, kPart_mul, pPart_mul, norm_mul, Complex.norm_real, mul_pow,
    ← mul_assoc, integral_mul_const, integral_const_mul, smul_eq_mul, liftMass]

theorem iterate_T_base (S : Finset (G d)) (p : G d → ℝ≥0∞) (n : ℕ) :
    (C.T (tilt 0) S (fun g => (p g).toReal))^[n] (C.base (tilt 0)) =
      C.J (tilt 0) (fun k => density S p n k) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, base, density]
    simp
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, T_J, tiltedTransfer_zero, density]

theorem negative_of_lifted_bound {S : Finset (G d)} {p : G d → ℝ≥0∞} (hd : 3 ≤ d)
    (hLaw : Law Γ S p) {M : ℝ}
    (hb : ∀ n, ∫ z, ‖(C.T (tilt 0) S (fun g => (p g).toReal))^[n]
      (C.base (tilt 0)) z‖ ^ 2 ∂dz Γ ≤ M) : ¬ Question := by
  refine negative_of_density_bound Γ hd hLaw (C := M / C.liftMass (tilt 0)) ?_
  intro n
  rw [le_div_iff₀ (C.liftMass_pos (continuous_tilt _)), mul_comm]
  have hn := hb n
  rw [C.iterate_T_base, C.integral_sq_J (f := fun k => (density S p n k : ℂ)) (continuous_tilt _)
    (Complex.continuous_ofReal.comp (continuous_density S p n))] at hn
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hn

end Cutoffs
end KLP.Haar
