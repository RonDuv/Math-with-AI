import KLP.Kernel.Orbit
import KLP.Energy.Local
import KLP.Renewal.Bootstrap

/-! A choice of stopped splittings on the unit frequency ball. Only the
operator, the normalized base and the mean determine the observables
in the bootstrap. No regularity of the stopping rule in frequency is
assumed. -/

open KLP.Haar KLP.Kernel KLP.Shell KLP.Scalar MeasureTheory
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section
namespace KLP.Closing

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {A : Cutoffs Γ} {R L a H g : ℝ} {w : Walk Γ R L}

abbrev Split (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)] :=
  Renewal.Splitting ℂ (ZL2 Γ)

structure Realizes (A : Cutoffs Γ) (w : Walk Γ R L) (θ : Weight 7) (s : Split Γ) : Prop where
  op : s.T = (walkAmp A w (continuous_tilt (phase L θ))).op.toLinearMap
  base : s.f = normalizedBase A (continuous_tilt (phase L θ))
  functional : s.m = (mean Γ).toLinearMap

namespace Realizes

variable {θ : Weight 7} {s : Split Γ} (h : Realizes A w θ s)
include h

theorem unit : mean Γ (normalizedBase A (continuous_tilt (phase L θ))) = 1 := by
  have hi := s.unit
  rw [h.base,h.functional] at hi
  exact hi

theorem scalar (n : ℕ) : s.omega n = omega w n θ := by
  rw [Renewal.Splitting.omega,h.op,h.base,h.functional]
  exact mean_normalized_orbit w h.unit n

theorem angular (n : ℕ) :
    (∫ k, ‖w.D n θ k‖^2 ∂rotationHaar 7) ≤ ‖(s.T ^ n) s.f‖^2 := by
  rw [h.op,h.base]
  exact angular_le_orbit w h.unit n

omit h in
theorem negative {s : Split Γ} (h0 : Realizes A w 0 s) {M : ℝ}
    (hb : ∀ n : ℕ, ‖(s.T ^ n) s.f‖ ≤ M) : ¬ Question := by
  refine negative_of_phase_bound A w (M := M) ?_
  intro n
  have h := hb n
  rw [h0.op,h0.base,normalized_zero] at h
  exact h

end Realizes

structure Family (A : Cutoffs Γ) (w : Walk Γ R L) (a H g : ℝ)
    (s : Weight 7 → Split Γ) : Prop where
  actual : ∀ θ, ‖θ‖ ≤ 1 → Realizes A w θ (s θ)
  packets : ∀ θ, ‖θ‖ ≤ 1 → ∀ M : ℝ, 1 ≤ M → ∀ N : ℕ, w.IH a M N →
    Renewal.PacketBounds (s θ) H (g*M) N

theorem exists_family
    (h : ∀ θ : Weight 7, ‖θ‖ ≤ 1 → ∃ s : Renewal.Splitting ℂ (ZL2 Γ),
      s.T = (walkAmp A w (continuous_tilt (phase L θ))).op.toLinearMap ∧
      s.f = normalizedBase A (continuous_tilt (phase L θ)) ∧
      s.m = (mean Γ).toLinearMap ∧
      ∀ M : ℝ, 1 ≤ M → ∀ N : ℕ, w.IH a M N → Renewal.PacketBounds s H (g*M) N) :
    ∃ s : Weight 7 → Split Γ, Family A w a H g s := by
  classical
  have h0 : ‖(0:Weight 7)‖ ≤ 1 := by simp
  let proj := fun θ : Weight 7 => if ‖θ‖ ≤ 1 then θ else 0
  have hp (θ : Weight 7) : ‖proj θ‖ ≤ 1 := by
    unfold proj
    split
    · assumption
    exact h0
  let s := fun θ => (h (proj θ) (hp θ)).choose
  refine ⟨s,fun θ hθ => ?_,fun θ hθ => ?_⟩
  · have he := (h (proj θ) (hp θ)).choose_spec
    have ha : Realizes A w (proj θ) (s θ) := ⟨he.1,he.2.1,he.2.2.1⟩
    rwa [show proj θ = θ from if_pos hθ] at ha
  exact (h (proj θ) (hp θ)).choose_spec.2.2.2

end KLP.Closing
