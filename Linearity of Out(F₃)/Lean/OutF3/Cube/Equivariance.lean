import OutF3.Cube.Codes
import OutF3.Cube.Normal

/-! Equivariance under the two signed rotations and the last inversion. -/

set_option autoImplicit false
namespace OutF3.Cube
open Nielsen Expr

theorem e_bar (x y : Letter) : e x (bar y) = (e x y)⁻¹ := by
  rcases y with ⟨j, b⟩
  cases b <;> simp [e, move, bar]

def Transport (g : Target) (p : S) : Prop :=
  ∀ x y : Letter, x.1 ≠ y.1 → g * e x y = e (p.1 x) (p.1 y) * g

theorem Transport.mul {g h : Target} {p q : S}
    (hg : Transport g p) (hh : Transport h q) : Transport (g * h) (p * q) := by
  intro x y hxy
  rw [mul_assoc, hh _ _ hxy, ← mul_assoc,
    hg _ _ ((act_fst_iff q x y).not.mpr hxy), act_mul, act_mul, mul_assoc]

def code (g : Expr) (p : S) (x : Letter) (j : Fin 3) : Expr :=
  (g * mv x (pos j)) * (mv (p.1 x) (p.1 (pos j)) * g)⁻¹

theorem transport_checked (g : Expr) (p : S)
    (h : ∀ (x : Letter) (j : Fin 3), x.1 ≠ j →
      ∀ i : Frame, (code g p x j).okAt i = true) : Transport g.denote p := by
  have hp (x : Letter) (j : Fin 3) (hx : x.1 ≠ j) :
      g.denote * e x (pos j) = e (p.1 x) (p.1 (pos j)) * g.denote :=
    eq_sound (g * mv x (pos j)) (mv (p.1 x) (p.1 (pos j)) * g) (h x j hx)
  intro x y hxy
  rcases letter_cases y with hy | hy
  · rw [hy]
    exact hp x y.1 hxy
  · rw [hy, act_bar, e_bar, e_bar]
    apply mul_left_cancel (a := e (p.1 x) (p.1 (pos y.1)))
    rw [← mul_assoc, ← hp _ _ hxy, mul_assoc, mul_inv_cancel, mul_one,
      mul_inv_cancel_left]

set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

theorem transportU : Transport U (rot a b) := by
  apply transport_checked Codes.U
  rintro ⟨j, b⟩
  fin_cases j <;> cases b <;> decide +kernel

theorem transportV : Transport V (rot b c) := by
  apply transport_checked Codes.V
  rintro ⟨j, b⟩
  fin_cases j <;> cases b <;> decide +kernel

theorem transportZ : Transport Z (flipAt 2) := by
  apply transport_checked Codes.Z
  rintro ⟨j, b⟩
  fin_cases j <;> cases b <;> decide +kernel

end OutF3.Cube
