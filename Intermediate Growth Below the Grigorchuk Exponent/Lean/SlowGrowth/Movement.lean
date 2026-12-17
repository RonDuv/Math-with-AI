import SlowGrowth.Track

/-! Gate identities on the first level. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Track
variable (P : Track)
@[simp] theorem bit_ne : (0 : Bit) ≠ 1 := by decide

/-- The final gate is controlled by this command alone among the coordinate
vectors. All earlier gates ignore it. -/
def finalBit : H := (0, 1)

theorem gate_zero (x : ℕ) : P.gate x 0 = 0 := by
  simp [gate, dot_zero]

theorem gate_add (x : ℕ) (g h : H) : P.gate x (g+h) = P.gate x g + P.gate x h := by
  unfold gate
  split <;> simp [dot_add]

theorem gate_final (x : ℕ) :
    P.gate x finalBit = if x + 2 = P.U then 1 else 0 := by
  simp [gate, finalBit, dot_zero]

theorem opens (x : ℕ) : ∃ h : H, P.gate x h = 1 := by
  by_cases e : x + 2 = P.U
  · exact ⟨finalBit, by simp [gate_final, e]⟩
  obtain ⟨b, hb⟩ := dot_exists (P.valid x)
  exact ⟨(b, 0), by simp [gate, e, hb]⟩

theorem h_left (h : H) {x : ℕ} (hx : x < P.U) (hp : x % 2 = 0) :
    step P.edge P.U (some h) x = if P.gate x h = 1 then x+1 else x := by
  simp only [step, edge, hx, hp, true_and]
  have : ¬ (0 < x ∧ (x - 1) % 2 = 0 ∧ P.gate (x - 1) h = 1) := by omega
  simp only [this, ↓reduceIte]

theorem h_right (h : H) {x : ℕ} (hp : x % 2 = 0) :
    step P.edge P.U (some h) (x+1) = if P.gate x h = 1 then x else x+1 := by
  simp [step, edge, hp, show (x+1)%2 ≠ 0 by omega]

theorem h_last (h : H) : step P.edge P.U (some h) P.U = P.U := by
  have := P.par
  have := P.large
  simp [step, edge, show (P.U - 1) % 2 ≠ 0 by omega]

@[simp] theorem c_zero : step P.edge P.U none 0 = 0 := by simp [step, edge]

theorem c_left {x : ℕ} (hx : x < P.U) (hp : x % 2 = 1) :
    step P.edge P.U none x = x + 1 := step_forward hx hp

theorem c_right {x : ℕ} (hp : x % 2 = 1) :
    step P.edge P.U none (x+1) = x := step_backward P.matching hp

theorem h_zero (x : ℕ) :
    step P.edge P.U (some 0) x = x := by simp [step, edge, gate_zero]

theorem h_add (g h : H) {x : ℕ} (hx : x ≤ P.U) :
    step P.edge P.U (some g) (step P.edge P.U (some h) x) =
      step P.edge P.U (some (g+h)) x := by
  have hpar := P.par
  by_cases ht : x = P.U
  · simp [ht, h_last]
  by_cases h0 : x % 2 = 0
  · have e : x < P.U := by omega
    rw [h_left P h e h0, h_left P (g+h) e h0, gate_add]
    rcases bit_cases (P.gate x g) with hg|hg <;>
      rcases bit_cases (P.gate x h) with hh|hh <;>
        simp [hg, hh, bit_add_self, h_left P g e h0, h_right P g h0]
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    have e : y < P.U := by omega
    have hy : y % 2 = 0 := by omega
    rw [h_right P h hy, h_right P (g+h) hy, gate_add]
    rcases bit_cases (P.gate y g) with hg|hg <;>
      rcases bit_cases (P.gate y h) with hh|hh <;>
        simp [hg, hh, bit_add_self, h_left P g e hy, h_right P g hy]

def left : P.I := ⟨0, by omega⟩
def second : P.I := ⟨1, by have := P.large; omega⟩
def last : P.I := ⟨P.U, by omega⟩

@[simp] theorem left_val : P.left.val = 0 := rfl
@[simp] theorem second_val : P.second.val = 1 := rfl
@[simp] theorem last_val : P.last.val = P.U := rfl
@[simp] theorem left_ne_second : P.left ≠ P.second := by
  intro h
  have := congrArg Fin.val h
  simp at this

@[simp] theorem root_none_left : P.root none P.left = P.left := Fin.ext P.c_zero

@[simp] theorem root_some_last (h : H) : P.root (some h) P.last = P.last :=
  Fin.ext (P.h_last h)

@[simp] theorem root_zero (x : P.I) : P.root (some 0) x = x := Fin.ext (P.h_zero x)

theorem root_add (g h : H) (x : P.I) :
    P.root (some g) (P.root (some h) x) = P.root (some (g+h)) x :=
  Fin.ext (P.h_add g h (Nat.le_of_lt_succ x.isLt))

end SlowGrowth.Path.Track
