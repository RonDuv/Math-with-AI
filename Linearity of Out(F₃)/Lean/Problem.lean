import Mathlib

set_option autoImplicit false

namespace OutF3

abbrev F := FreeGroup (Fin 3)

def IsInner (φ : MulAut F) : Prop :=
  ∃ g : F, ∀ x : F, φ x = g * x * g⁻¹

def LinearOverC : Prop :=
  ∃ d : ℕ, 0 < d ∧
    ∃ ρ : MulAut F →* Matrix.GeneralLinearGroup (Fin d) ℂ,
      ∀ φ : MulAut F, ρ φ = 1 ↔ IsInner φ

end OutF3
