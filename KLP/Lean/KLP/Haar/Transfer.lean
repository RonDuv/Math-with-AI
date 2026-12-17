import KLP.Haar.Action
import KLP.Endpoint
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Reduction to densities of the forward iterates on the compact rotation group.
The densities need not be invariant under right diagonal signs. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ} {Γ : Subgroup (G d)} {S : Finset (G d)} {p : G d → ℝ≥0∞}
variable {f : ℕ → rotations d → ℝ}

local instance (d : ℕ) : MeasurableSpace (rotations d) := borel _

/-- Integral recurrence on rotations, with each generator acting on the left. -/
def IntegralForward (S : Finset (G d)) (p : G d → ℝ≥0∞)
    (f : ℕ → rotations d → ℝ) : Prop :=
  ∀ n U, isBorel U → (∫ k in U, f (n+1) k ∂rotationHaar d) =
    ∑ g ∈ S, (p g).toReal * ∫ k in act g ⁻¹' U, f n k ∂rotationHaar d

theorem orbit_eq_setIntegral (hp : (∑ g ∈ S, p g) = 1)
    (h₀ : f 0 = fun _ => 1) (hf : IntegralForward S p f)
    (n : ℕ) (A : Set (Flags d)) (hA : isBorel A) :
    (Endpoint.orbit S p (reference d) n A).toReal =
      ∫ k in flagProj ⁻¹' A, f n k ∂rotationHaar d := by
  have horb := Endpoint.orbit_forward S p (reference d)
  have hu := horb.univ hp (reference_smooth d).1
  have hfin (n : ℕ) (U : Set (Flags d)) : Endpoint.orbit S p (reference d) n U ≠ ∞ :=
    ne_top_of_le_ne_top ((hu n).trans_ne ENNReal.one_ne_top) (measure_mono (Set.subset_univ _))
  induction n generalizing A with
  | zero =>
    rw [Endpoint.orbit, h₀, reference_apply hA, setIntegral_one_eq_measureReal, measureReal_def]
  | succ n ih =>
    rw [horb _ _ hA, ENNReal.toReal_sum (fun g hg =>
      ENNReal.mul_ne_top (Endpoint.weight_ne_top hp hg) (hfin n _)),
      hf n _ ((continuous_flagProj d).borel_measurable hA)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ENNReal.toReal_mul, ih _ (Endpoint.pulled_borel g hA), pulled_preimage]

theorem negative_of_rotation_integral_sq (hd : 3 ≤ d) (hΓ : Lattice Γ)
    (hLaw : Law Γ S p) (h₀ : f 0 = fun _ => 1) (hf : IntegralForward S p f)
    {K : ℝ} (hmeas : ∀ n, AEStronglyMeasurable (f n) (rotationHaar d))
    (hint : ∀ n, Integrable (fun k => f n k ^ 2) (rotationHaar d))
    (hsq : ∀ n, ∫ k, f n k ^ 2 ∂rotationHaar d ≤ K) :
    ¬ Question := by
  apply Endpoint.negative_of_orbit_sqrt hd hΓ hLaw (reference_smooth d) (C := Real.sqrt K)
  intro n A hA
  rw [orbit_eq_setIntegral hLaw.2.1 h₀ hf n A hA, reference_apply hA]
  exact Endpoint.setIntegral_le_sqrt (hmeas n) (hint n) (hsq n)
    (ne_top_of_le_ne_top ((rotationHaar_univ d).trans_ne ENNReal.one_ne_top)
      (measure_mono (Set.subset_univ _)))

end KLP.Haar
