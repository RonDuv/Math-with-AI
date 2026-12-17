import Mathlib.Algebra.Group.Subgroup.Basic

/-! Algebraic form of the bounded product certificate. -/
set_option autoImplicit false
namespace OrderT
variable {H : Type} [Group H]

structure Relations (s : Fin 4 → H) : Prop where
  ab : s 0 * s 1 = s 1 * s 0
  Wa : (s 2)⁻¹ * s 0 * s 2 = s 0 * (s 1)^4
  Wb : (s 2)⁻¹ * s 1 * s 2 = s 1
  Ra : (s 3)⁻¹ * s 0 * s 3 = s 1
  Rb : (s 3)⁻¹ * s 1 * s 3 = s 0

def extractWord (s t : Fin 4 → H) (k c : Fin 5 → H) (i : Fin 5) (n : ℕ) : H :=
  let B := ((s 0)^n)⁻¹ * (t 0)^n
  c i * (B * k i * B⁻¹ * (k i)⁻¹) * (c i)⁻¹

def Packed (s t : Fin 4 → H) (k c : Fin 5 → H) (r g : H) (j : ℤ) : Prop :=
  ∃ f : Fin 5 → H,
    (∀ i, ∃ n, f i = extractWord s t k c i n) ∧
    g = r^j * f 0 * f 1 * f 2 * f 3 * f 4

end OrderT
