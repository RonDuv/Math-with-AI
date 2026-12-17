import Mathlib.GroupTheory.Perm.Basic

/-! A permutation with an outgoing group label at each index. -/
namespace OutF3

@[ext]
structure Wreath (I G : Type) [Group G] where
  p : Equiv.Perm I
  f : I → G

namespace Wreath
variable {I G : Type} [Group G]

instance : Group (Wreath I G) where
  one := ⟨1, fun _ => 1⟩
  mul x y := ⟨x.p * y.p, fun i => x.f (y.p i) * y.f i⟩
  inv x := ⟨x.p⁻¹, fun i => (x.f (x.p⁻¹ i))⁻¹⟩
  mul_assoc x y z := by
    apply Wreath.ext
    · exact mul_assoc _ _ _
    · funext i
      exact mul_assoc _ _ _
  one_mul x := by
    apply Wreath.ext
    · exact one_mul _
    · funext i
      exact one_mul _
  mul_one x := by
    apply Wreath.ext
    · exact mul_one _
    · funext i
      exact mul_one _
  inv_mul_cancel x := by
    apply Wreath.ext
    · exact inv_mul_cancel _
    · funext i
      change (x.f (x.p⁻¹ (x.p i)))⁻¹ * x.f i = 1
      simp

@[simp] theorem one_p : (1 : Wreath I G).p = 1 := rfl
@[simp] theorem one_f (i : I) : (1 : Wreath I G).f i = 1 := rfl
@[simp] theorem mul_p (x y : Wreath I G) : (x * y).p = x.p * y.p := rfl
@[simp] theorem mul_f (x y : Wreath I G) (i : I) :
    (x * y).f i = x.f (y.p i) * y.f i := rfl
@[simp] theorem inv_p (x : Wreath I G) : x⁻¹.p = x.p⁻¹ := rfl
@[simp] theorem inv_f (x : Wreath I G) (i : I) : x⁻¹.f i = (x.f (x.p⁻¹ i))⁻¹ := rfl

end Wreath
end OutF3
