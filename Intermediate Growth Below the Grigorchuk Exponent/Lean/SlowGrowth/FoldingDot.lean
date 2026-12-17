import SlowGrowth.Path

/-! The binary linear tests used for gates. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem bit_add_self (x : Bit) : x + x = 0 := by
  revert x
  decide

theorem dot_comm (a b : V) : dot a b = dot b a := by
  simp [dot, mul_comm]

theorem dot_add (a b c : V) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_zero (a : V) : dot a 0 = 0 := by
  simp [dot]

theorem dot_exists {a : V} (ha : a ≠ 0) : ∃ b : V, dot a b = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    exact ha (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp [dot, (bit_cases (a i)).resolve_left hi]

end SlowGrowth.Path
