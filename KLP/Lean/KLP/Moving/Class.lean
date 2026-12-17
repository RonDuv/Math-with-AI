import KLP.Prefix.Norm
import KLP.Spectral.Shell
import KLP.Spectral.Quotient
import KLP.Returns.Terminal

/-! Masks for a single term of the stopped telescope. The seminorm
uses the two true times involved in a split of the prefix. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Prefix KLP.Spectral KLP.Kernel
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {Γ : Subgroup (G 7)} {R L : ℝ}

def Close (w : Walk Γ R L) (g : G 7) (k l : K) (d : ℝ) : Prop :=
  ‖tOut g k - tOut g l‖ ≤ d ∧
    ∀ s ∈ w.S, ‖sigma s (act g⁻¹ k) - sigma s (act g⁻¹ l)‖ ≤ d

structure Boundary (w : Walk Γ R L) (n p : ℕ) (J : Finset Cell)
    (b : Cell → Mask) (D Λ δ q : ℝ) (i : Dir) : Prop where
  supported : ∀ B ∈ J, Prefix.Supported (w.products n) R (D*p) 0 1 B (b B)
  location : ∀ B ∈ J, ∀ g ∈ w.products n, ∀ k, b B g k ≠ 0 →
    |gaps (tOut g k) i - R * (B i : ℝ) - R*p*q| ≤ δ*(R*p)
  lip : ∀ B ∈ J, ∀ g ∈ w.products n, ∀ k l d,
    Close w g k l d → |b B g k - b B g l| ≤ Λ*d

variable [DiscreteTopology Γ] [CompactSpace (Z Γ)]

def project (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    (R : ℝ) (B : Cell) : ZL2 Γ →L[ℂ] ZL2 Γ :=
  ((quotient Γ).column axis_ne).shellProj R B

/-- Terminal estimates for the prefix. The constant H is common to the
three Hilbert space estimates and the full Lipschitz bound. -/
structure Terminal (F : C(Z Γ, ℂ)) (t β C H : ℝ) : Prop where
  nonneg : 0 ≤ H
  norm : ‖asL2 Γ F‖ ≤ H
  lipP : Returns.PLip Γ (asL2 Γ F) H
  low : ‖(Returns.colX Γ).proj (measurable_low (Real.exp (β*t))) (asL2 Γ F)‖ ≤
    Real.exp (-β*t) * H
  sup : ‖F‖ ≤ Real.exp (C*t) * H
  lip : ∀ z g, ‖F (zAct z g) - F z‖ ≤ Real.exp (C*t) * H * inc g

end KLP.Moving
