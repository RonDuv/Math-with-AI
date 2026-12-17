import KLP.Moving.Class
import KLP.Kernel.ZBound
import KLP.Renewal.Power

/-! Inputs from the stopped return recursion. -/
open KLP.Haar KLP.Kernel KLP.Renewal KLP.Moving
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]

/-- The spectral and regularity data on a high excursion starting from a reset. -/
structure Terms (s : Splitting ℂ (ZL2 Γ)) (R K β η u : ℝ) : Prop where
  op : ∀ f, ‖s.T f‖ ≤ K * ‖f‖
  resets : ∀ l : ℕ, ‖s.F l‖ ≤ K * Real.exp (-η*R*l)
  first : ∀ j l : ℕ, 1 ≤ j →
    ‖s.G j (s.F l)‖ ≤ K^j * u * Real.exp (-η*R*l)
  err : ∀ j l : ℕ, 1 ≤ j →
    ‖s.E j (s.F l)‖ ≤ Real.exp (-η*R*((j:ℝ)+l))
  regular : ∀ j l : ℕ, 1 ≤ j → ∃ f : C(Z Γ, ℂ),
    asL2 Γ f = s.G j (s.F l) ∧ ZBound (Real.exp (K*R*((j:ℝ)+l))) f
  terminal : ∀ p l : ℕ, 4 ≤ p → l+3 ≤ p → ∃ f : C(Z Γ, ℂ),
    asL2 Γ f = s.T (s.G (p-2) (s.F l)) ∧
    Terminal f (R*p) β K (K^p * Real.exp (-η*R*l))

end KLP.Telescope
