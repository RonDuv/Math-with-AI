import Surface29.FiberSlide
import Surface29.FiberFour
import Surface29.FiberDouble

/-!
# Concentrating the two residual signs

The words in three changes of basis are short finite calculations in
the mod-two sign coordinates. They induce automorphisms of the literal
surface presentations.
-/
set_option autoImplicit false
namespace Surface29.Fiber.Change

variable {n : ℕ}
inductive Move | L | R | M | J

def step (n : ℕ) : Move → MulAut (Surface (n+2))
  | .L => rotate (n+1)
  | .R => (rotate (n+1)).symm
  | .M => mix n
  | .J => interchange (n+2)

def bits (P : Pairs (n+2) Bit) : Move → Pairs (n+2) Bit
  | .L => left P
  | .R => right P
  | .J => (P.2,P.1)
  | .M => (replace (P.1 0) (P.1 (Fin.succ 0) * P.1 0) P.1,
            replace (P.2 0 * P.2 (Fin.succ 0)) (P.2 (Fin.succ 0)) P.2)

private theorem odd_slide (a b c d : Bit) :
    c*d⁻¹*c⁻¹*b*a*b⁻¹*c*d = c*a ∧ c*d⁻¹*c⁻¹*b = b*d := by
  cases a <;> cases b <;> cases c <;> cases d <;> exact ⟨rfl,rfl⟩

theorem val_step (f : Surface (n+2) →* Bit) (r : Move) :
    values (f.comp (step n r).toMonoidHom) = bits (values f) r := by
  cases r
  · exact val_L f
  · exact val_R f
  · refine (val_M f).trans ?_
    generalize values f = p
    dsimp only [slide,bits]
    rw [(odd_slide (p.1 0) (p.2 0) (p.1 (Fin.succ 0)) (p.2 (Fin.succ 0))).1,
      (odd_slide (p.1 0) (p.2 0) (p.1 (Fin.succ 0)) (p.2 (Fin.succ 0))).2]
  · refine (val_J f).trans ?_
    apply eq_pairs
    · intro i
      exact Bit.conj _ _
    · intro i
      exact Bit.inv _

def run (n : ℕ) : List Move → MulAut (Surface (n+2))
  | [] => 1
  | r::w => step n r * run n w

def trace (P : Pairs (n+2) Bit) : List Move → Pairs (n+2) Bit
  | [] => P
  | r::w => trace (bits P r) w

theorem val_run (f : Surface (n+2) →* Bit) (w : List Move) :
    values (f.comp (run n w).toMonoidHom) = trace (values f) w := by
  induction w generalizing f with
  | nil => rfl
  | cons r w ih =>
    change values ((f.comp (step n r).toMonoidHom).comp (run n w).toMonoidHom) = _
    rw [ih,val_step,trace]

def doubleBits (P : Pairs (n+1) Bit) : Pairs (n+n+1) Bit :=
  let X := fun i : Fin n => P.1 i.succ
  let Y := fun i : Fin n => P.2 i.succ
  (Fin.cons 1 (Fin.append X X), Fin.cons (P.2 0) (Fin.append Y Y))

theorem val_double (f : Surface (n+1) →* Bit) :
    values (f.comp (Double.j n)) = doubleBits (values f) := by
  apply eq_pairs
  · intro i
    refine Fin.cases ?_ ?_ i
    · change f (Double.j n (Double.A n)) = 1
      rw [Double.jA,map_mul,Bit.sq]
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro l
        change f (Double.j n (Double.U₀ n l)) = _
        rw [Double.jU₀]
        simp only [doubleBits,Fin.cons_succ,Fin.append_left]
        rfl
      · intro l
        change f (Double.j n (Double.U₁ n l)) = _
        rw [Double.jU₁,map_mul,map_mul,map_inv,Bit.conj]
        simp only [doubleBits,Fin.cons_succ,Fin.append_right]
        rfl
  · intro i
    refine Fin.cases ?_ ?_ i
    · change f (Double.j n (Double.B n)) = f (Double.Y n)
      rw [Double.jB]
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro l
        change f (Double.j n (Double.V₀ n l)) = _
        rw [Double.jV₀]
        simp only [doubleBits,Fin.cons_succ,Fin.append_left]
        rfl
      · intro l
        change f (Double.j n (Double.V₁ n l)) = _
        rw [Double.jV₁,map_mul,map_mul,map_inv,Bit.conj]
        simp only [doubleBits,Fin.cons_succ,Fin.append_right]
        rfl

def ex : Pairs 4 Bit := (fun _ => Bit.odd,fun _ => 1)
def ey : Pairs 4 Bit := (fun _ => 1,fun _ => Bit.odd)

theorem val_ex : values (signX.comp Four.j) = ex := by
  apply eq_pairs <;> intro i <;>
    simp only [values, MonoidHom.comp_apply, Four.jx, Four.jy, Four.X, Four.Y, map_mul, map_inv,
      Bit.conj, signX, Bit.char_x, Bit.char_y, ex]

theorem val_ey : values (signY.comp Four.j) = ey := by
  apply eq_pairs <;> intro i <;>
    simp only [values, MonoidHom.comp_apply, Four.jx, Four.jy, Four.X, Four.Y, map_mul, map_inv,
      Bit.conj, signY, Bit.char_x, Bit.char_y, ey]

def unitX (n : ℕ) : Pairs (n+1) Bit :=
  (Fin.cons Bit.odd (fun _ => 1),fun _ => 1)

theorem val_sign (n : ℕ) : values (Double.sign n) = unitX n := by
  apply eq_pairs
  · intro i
    exact surfHom_x _ _ _ _
  · intro i
    exact surfHom_y _ _ _ _

def w₄ : List Move := [.M,.R,.M,.R,.M]
def w₇ : List Move := [.J,.R,.M,.L,.M,.R,.M,.R,.R,.M,.L,.M,.R,.M,.R,.M]

theorem first_check : trace (n := 2) ex w₄ = unitX 3 := by
  apply eq_pairs <;> intro i <;> fin_cases i <;> rfl

theorem second_check : trace (n := 5) (doubleBits (n := 3) (trace (n := 2) ey w₄)) w₇ =
    unitX 6 := by
  apply eq_pairs <;> intro i <;> fin_cases i <;> rfl

def change₄ : MulAut (Surface 4) := run 2 w₄
def change₇ : MulAut (Surface 7) := run 5 w₇
def j₄ : Surface 4 →* O := Four.j.comp change₄.toMonoidHom
def j₇ : Surface 7 →* O := (j₄.comp (Double.j 3)).comp change₇.toMonoidHom

theorem sign₄ : signX.comp j₄ = Double.sign 3 := by
  apply ext
  change values ((signX.comp Four.j).comp (run 2 w₄).toMonoidHom) = _
  rw [val_run,val_ex,first_check,val_sign]

theorem sign₇ : signY.comp j₇ = Double.sign 6 := by
  apply ext
  change values ((((signY.comp Four.j).comp (run 2 w₄).toMonoidHom).comp
    (Double.j 3)).comp (run 5 w₇).toMonoidHom) = _
  rw [val_run,val_double,val_run,val_ey,second_check,val_sign]

end Surface29.Fiber.Change
