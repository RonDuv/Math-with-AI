import OrderT.Ordered
import OrderT.Fragment

/-! The word space is fixed before taking the fixed point. Every member of the
resulting subgroup is exactly an evaluation of a word. -/
set_option autoImplicit false
noncomputable section
namespace OrderT
namespace Words

abbrev Letter := (Fin 4 ⊕ Fin 4) ⊕ ((Fin 5 ⊕ Fin 5) ⊕ Unit)
abbrev Word := List (Letter × Bool)
abbrev Job := Word × ℤ × Fin 5

variable (F : Input) (k c : Fin 5 → Lift)

def letter : Letter → Input → Lift
  | .inl (.inl i) => fun _ => F.val i
  | .inl (.inr i) => fun Y => Y.val i
  | .inr (.inl (.inl i)) => fun _ => k i
  | .inr (.inl (.inr i)) => fun _ => c i
  | .inr (.inr _) => fun _ => eighth

def eval : Word → Input → Lift
  | [] => fun _ => 1
  | (i,true)::w => fun Y => letter F k c i Y * eval w Y
  | (i,false)::w => fun Y => (letter F k c i Y)⁻¹ * eval w Y

theorem eval_append (Y : Input) (v w : Word) :
    eval F k c (v ++ w) Y = eval F k c v Y * eval F k c w Y := by
  induction v with
  | nil => simp [eval]
  | cons p v ih =>
    rcases p with ⟨i,_|_⟩ <;> simp only [List.cons_append,eval,ih,mul_assoc]

theorem eval_inv (Y : Input) (w : Word) : ∃ v, eval F k c v Y = (eval F k c w Y)⁻¹ := by
  induction w with
  | nil => exact ⟨[],by simp [eval]⟩
  | cons p w ih =>
    obtain ⟨v,hv⟩ := ih
    rcases p with ⟨i,b⟩
    refine ⟨v ++ [(i,!b)],?_⟩
    rw [eval_append,hv]
    cases b <;> simp [eval]

def subgroup (Y : Input) : Subgroup Lift where
  carrier := {g | ∃ w, eval F k c w Y = g}
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨v ++ w,eval_append F k c Y v w⟩
  inv_mem' := by
    rintro _ ⟨v,rfl⟩
    exact eval_inv F k c Y v

theorem letter_mem (Y : Input) (i : Letter) : letter F k c i Y ∈ subgroup F k c Y :=
  ⟨[(i,true)],mul_one _⟩

variable (hk : ∀ i, ∃ L : ℝ, Bi L (k i)) (hc : ∀ i, ∃ L : ℝ, Bi L (c i))
include hk hc

theorem letter_admissible (i : Letter) : Admissible (letter F k c i) := by
  rcases i with (i|i)|((i|i)|u)
  · exact Admissible.const (F.property i).1
  · exact Admissible.var i
  · exact Admissible.const (hk i).choose_spec
  · exact Admissible.const (hc i).choose_spec
  · exact Admissible.const (Bi.rot (1/8))

theorem eval_admissible (w : Word) : Admissible (eval F k c w) := by
  induction w with
  | nil => exact Admissible.const Bi.ident
  | cons p w ih =>
    obtain ⟨i,b⟩ := p
    have a := letter_admissible F k c hk hc i
    cases b
    · exact a.inv.mul ih
    · exact a.mul ih

end Words
end OrderT
