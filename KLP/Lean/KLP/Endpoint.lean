import KLP.Endpoint.Flags
import KLP.Endpoint.Real

/-! Conditional reductions to uniform square-root and second-moment estimates.
All hypotheses are on the exact flag quotient, smooth reference and law in `Problem.lean`.
An initial probability suffices, since the recurrence preserves total mass. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace KLP.Endpoint

variable {d : ℕ} {Γ : Subgroup (G d)} {S : Finset (G d)} {p : G d → ℝ≥0∞}
variable {m : BorelMeasure (Flags d)} {μ : ℕ → BorelMeasure (Flags d)}

local instance (d : ℕ) : MeasurableSpace (Flags d) := borel _

theorem negative_of_sqrt (hd : 3 ≤ d) (hΓ : Lattice Γ) (hLaw : Law Γ S p)
    (hm : SmoothReference m) (hf : Forward S p μ) (h₀ : μ 0 Set.univ = 1)
    {C : ℝ} (hb : ∀ n A, isBorel A → (μ n A).toReal ≤ C * Real.sqrt (m A).toReal) :
    ¬ Question :=
  negative_of_control hd hΓ hLaw hm hf h₀
    (Controls.of_sqrt (hm.1.trans_ne ENNReal.one_ne_top)
      (fun n => (hf.univ hLaw.2.1 h₀ n).trans_ne ENNReal.one_ne_top) hb)

theorem negative_of_lintegral_sq (hd : 3 ≤ d) (hΓ : Lattice Γ) (hLaw : Law Γ S p)
    (hm : SmoothReference m) (hf : Forward S p μ) (h₀ : μ 0 Set.univ = 1)
    {K : ℝ≥0∞} (hK : K ≠ ∞) {f : ℕ → Flags d → ℝ≥0∞}
    (hmeas : ∀ n, AEMeasurable (f n) m) (hdens : ∀ n, μ n = m.withDensity (f n))
    (hsq : ∀ n, ∫⁻ x, f n x ^ 2 ∂m ≤ K) :
    ¬ Question :=
  negative_of_control hd hΓ hLaw hm hf h₀
    (Controls.of_lintegral_sq (hm.1.trans_ne ENNReal.one_ne_top) hK hmeas hdens hsq)

theorem negative_of_integral_sq (hd : 3 ≤ d) (hΓ : Lattice Γ) (hLaw : Law Γ S p)
    (hm : SmoothReference m) (hf : Forward S p μ) (h₀ : μ 0 Set.univ = 1)
    {K : ℝ} {f : ℕ → Flags d → ℝ} (hmeas : ∀ n, AEStronglyMeasurable (f n) m)
    (hint : ∀ n, Integrable (fun x => f n x ^ 2) m)
    (hdens : ∀ n A, isBorel A → (μ n A).toReal = ∫ x in A, f n x ∂m)
    (hsq : ∀ n, ∫ x, f n x ^ 2 ∂m ≤ K) :
    ¬ Question :=
  negative_of_control hd hΓ hLaw hm hf h₀
    (Controls.of_integral_sq (hm.1.trans_ne ENNReal.one_ne_top)
      (fun n => (hf.univ hLaw.2.1 h₀ n).trans_ne ENNReal.one_ne_top) hmeas hint hdens hsq)

/-- The canonical orbit starts at the smooth probability. -/
theorem negative_of_orbit_sqrt (hd : 3 ≤ d) (hΓ : Lattice Γ) (hLaw : Law Γ S p)
    (hm : SmoothReference m) {C : ℝ}
    (hb : ∀ n A, isBorel A → (orbit S p m n A).toReal ≤ C * Real.sqrt (m A).toReal) :
    ¬ Question :=
  negative_of_sqrt hd hΓ hLaw hm (orbit_forward S p m) hm.1 hb

theorem negative_of_orbit_integral_sq (hd : 3 ≤ d) (hΓ : Lattice Γ) (hLaw : Law Γ S p)
    (hm : SmoothReference m)
    {K : ℝ} {f : ℕ → Flags d → ℝ} (hmeas : ∀ n, AEStronglyMeasurable (f n) m)
    (hint : ∀ n, Integrable (fun x => f n x ^ 2) m)
    (hdens : ∀ n A, isBorel A → (orbit S p m n A).toReal = ∫ x in A, f n x ∂m)
    (hsq : ∀ n, ∫ x, f n x ^ 2 ∂m ≤ K) :
    ¬ Question :=
  negative_of_integral_sq hd hΓ hLaw hm (orbit_forward S p m) hm.1 hmeas hint hdens hsq

end KLP.Endpoint
