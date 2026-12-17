import OrderT.FragData
import Mathlib.Tactic.FinCases

/-! Fragmentation with fixed support arcs. The choice of five families is
made simultaneously for *all* inputs, including those where the chosen
integer does not give a valid factorization of the original lift. -/

set_option autoImplicit false
noncomputable section
namespace OrderT

namespace Frag

def pack {α : Type} (s t u v w : α) (i : Fin 5) : α :=
  match i.val with
  | 0 => s
  | 1 => t
  | 2 => u
  | 3 => v
  | _ => w

end Frag

def dl : Fin 5 → ℝ := Frag.pack (-1/4) 0 (1/4) 0 (1/4)
def dr : Fin 5 → ℝ := Frag.pack (1/4) (3/4) 1 (3/4) 1

theorem frag_span (i : Fin 5) : dl i < dr i ∧ dr i < dl i + 1 := by
  fin_cases i <;> norm_num [dl,dr,Frag.pack]

theorem Frag.exists_factors (F : Input → Lift) (j : ℤ) :
    ∃ P : Fin 5 → Input → Lift, Admissible F →
      (∀ i, Admissible (P i)) ∧ (∀ i X, Supported (P i X) (dl i) (dr i)) ∧
      ∀ X, |F X 0 - j/8| ≤ 1/8 →
        F X = (Lift.rot (1/8)) ^ j * P 0 X * P 1 X * P 2 X * P 3 X * P 4 X := by
  by_cases h : Admissible F
  · obtain ⟨A,V,hA,hV,ha,hz,hav⟩ := removeZero h j
    obtain ⟨B,C,H,hB,hC,hH,hb,hc,hz',hh,hv⟩ := middle hV hz
    obtain ⟨D,E,hD,hE,hd,he,hu⟩ := halve hH hz' hh
    refine ⟨pack A B C D E,fun _ => ⟨?_,?_,?_⟩⟩
    · intro i
      fin_cases i
      · exact hA
      · exact hB
      · exact hC
      · exact hD
      · exact hE
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
      · exact hd
      · exact he
    · intro X hj
      rw [hav X hj,hv X,hu X]
      change _ = (Lift.rot (1/8)) ^ j * A X * B X * C X * D X * E X
      simp only [mul_assoc]
  exact ⟨fun _ _ => 1,fun h' => (h h').elim⟩

def frag (F : Input → Lift) (j : ℤ) : Fin 5 → Input → Lift := (Frag.exists_factors F j).choose

variable {F : Input → Lift}

theorem frag_admissible (h : Admissible F) (j : ℤ) (i : Fin 5) : Admissible (frag F j i) :=
  ((Frag.exists_factors F j).choose_spec h).1 i

theorem frag_support (h : Admissible F) (j : ℤ) (i : Fin 5) (X : Input) :
    Supported (frag F j i X) (dl i) (dr i) :=
  ((Frag.exists_factors F j).choose_spec h).2.1 i X

theorem frag_eq (h : Admissible F) (j : ℤ) (X : Input) (hj : |F X 0 - j/8| ≤ 1/8) :
    F X = (Lift.rot (1/8)) ^ j * frag F j 0 X * frag F j 1 X * frag F j 2 X *
      frag F j 3 X * frag F j 4 X :=
  ((Frag.exists_factors F j).choose_spec h).2.2 X hj

end OrderT

