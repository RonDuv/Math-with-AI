import KLP.Spectral.Lie
import KLP.Spectral.Ergodic
import KLP.Haar.Hilbert

/-! The concrete spectral estimates on the normalized compact quotient. -/
noncomputable section
open MeasureTheory KLP.Haar
open scoped QuotientGroup KLP.Haar.Borel ComplexInnerProductSpace

namespace KLP.Spectral

variable {d : ℕ} {i j l : Fin d} (Γ : Subgroup (G d))
  [DiscreteTopology Γ] [CompactSpace (Z Γ)]

/-- The right regular representation in the inverse representative convention. -/
def quotient : SLRep d (ZL2 Γ) where
  act := translate Γ
  one_act := translate_one Γ
  mul_act := translate_mul Γ
  strong := continuous_translate Γ

@[simp] theorem quotient_act (g : G d) : (quotient Γ).act g = translate Γ g := rfl

theorem quotient_centered (f : ZL2 Γ) (hf : ∫ z, f z ∂dz Γ = 0) :
    (quotient Γ).Centered f :=
  centered_of_zAct Γ (quotient Γ) (translate_ae Γ) f hf

theorem quotient_root_low (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (f : ZL2 Γ) (hf : ∫ z, f z ∂dz Γ = 0)
    {q L τ : ℝ} (hq : 0 < q) (hτ : 0 ≤ τ) (hscale : 2*τ ≤ q^8) (hL : 0 ≤ L)
    (hlip : ∀ t, 0 ≤ t → t ≤ 3*q^2 → ‖f - translate Γ (root hij t) f‖ ≤ L*t) :
    ‖((quotient Γ).rootAct hij.symm).proj (measurable_low τ) f‖ ≤ 4*q*(‖f‖ + 3*L) :=
  (quotient Γ).root_low hij hil hjl f (quotient_centered Γ f hf) hq hτ hscale hL hlip

theorem quotient_diagonal_mixing (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (D : G d) (w : Fin d → ℝ) (hD : D.val = Matrix.diagonal w) (hw : ∀ k, 0 < w k)
    (f g : ZL2 Γ) (hf : ∫ z, f z ∂dz Γ = 0) (hg : ∫ z, g z ∂dz Γ = 0)
    {h L M : ℝ} (hh : 0 < h) (hratio : w j ≤ h^6 * w i) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLf : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - translate Γ (root hij t) f‖ ≤ L*t)
    (hMg : ∀ t, 0 ≤ t → t ≤ 3*h → ‖g - translate Γ (root hij.symm t) g‖ ≤ M*t) :
    ‖⟪translate Γ D f, g⟫‖ ≤ h * (‖f‖ + 3*L) * ‖g‖ + ‖f‖ * (h * (‖g‖ + 3*M)) :=
  (quotient Γ).diagonal_mixing hij hil hjl D w hD hw f g (quotient_centered Γ f hf)
    (quotient_centered Γ g hg) hh hratio hL hM hLf hMg

theorem quotient_heisenberg (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (f : ZL2 Γ)
    {A B h L : ℝ} (hA : 0 < A) (hB : 0 < B) (hh : 0 < h) (hscale : B ≤ A*h^3)
    (hL : 0 ≤ L) (hlip : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - translate Γ (root hij t) f‖ ≤ L*t) :
    ‖((quotient Γ).rootAct hjl).proj (measurable_low B) f‖ ≤
      ‖((quotient Γ).rootAct hil).proj (measurable_low A) f‖ + h*(‖f‖ + 3*L) :=
  (quotient Γ).heisenberg hij hil hjl f hA hB hh hscale hL hlip

end KLP.Spectral
