import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A group of increasing bijections of the line commuting with unit translation. -/
set_option autoImplicit false
noncomputable section
namespace OrderT

structure Lift where
  toFun : ℝ → ℝ
  strict : StrictMono toFun
  onto : Function.Surjective toFun
  shift : ∀ x, toFun (x + 1) = toFun x + 1

namespace Lift

instance : FunLike Lift ℝ ℝ where
  coe := toFun
  coe_injective := by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h; congr

@[ext] theorem ext {f g : Lift} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem sm (f : Lift) : StrictMono f := f.strict
theorem mono (f : Lift) : Monotone f := f.sm.monotone
theorem inj (f : Lift) : Function.Injective f := f.sm.injective
@[simp] theorem add_one (f : Lift) (x : ℝ) : f (x + 1) = f x + 1 := f.shift x

instance : One Lift := ⟨⟨id, strictMono_id, Function.surjective_id, fun _ => rfl⟩⟩

instance : Mul Lift where
  mul f g := ⟨f ∘ g, f.sm.comp g.sm, f.onto.comp g.onto, by
    intro x
    simp only [Function.comp_apply, add_one]⟩

instance : Inv Lift where
  inv f :=
    let i := Function.invFun f
    have hi : ∀ x, f (i x) = x := Function.rightInverse_invFun f.onto
    have hj : ∀ x, i (f x) = x := Function.leftInverse_invFun f.inj
    ⟨i, by
        intro x y h
        by_contra! h'
        have t := f.mono h'
        rw [hi, hi] at t
        exact (not_le.mpr h) t,
      fun x => ⟨f x, hj x⟩, by
        intro x
        apply f.inj
        rw [hi, add_one, hi]⟩

@[simp] theorem mul_apply (f g : Lift) (x : ℝ) : (f * g) x = f (g x) := rfl
@[simp] theorem one_apply (x : ℝ) : (1 : Lift) x = x := rfl
@[simp] theorem inv_apply (f : Lift) (x : ℝ) : f⁻¹ (f x) = x :=
  Function.leftInverse_invFun f.inj x
@[simp] theorem apply_inv (f : Lift) (x : ℝ) : f (f⁻¹ x) = x :=
  Function.rightInverse_invFun f.onto x

instance : Group Lift where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := ext (inv_apply f)

def rot (t : ℝ) : Lift :=
  ⟨fun x => x + t, fun _ _ h => add_lt_add_left h t, fun y => ⟨y-t, sub_add_cancel y t⟩,
    fun x => by ring⟩

@[simp] theorem rot_apply (t x : ℝ) : rot t x = x+t := rfl

theorem add_nat (f : Lift) (x : ℝ) (n : ℕ) : f (x + n) = f x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, add_one, ih, add_assoc]

@[simp] theorem add_int (f : Lift) (x : ℝ) (n : ℤ) : f (x + n) = f x + n := by
  cases n with
  | ofNat n => simpa using f.add_nat x n
  | negSucc n =>
    have h := f.add_nat (x + (Int.negSucc n : ℝ)) (n+1)
    push_cast at h ⊢
    rw [show x + -((n : ℝ) + 1) + (n + 1) = x by ring] at h
    linarith

theorem sub_int (f : Lift) (x : ℝ) (n : ℤ) : f (x - n) = f x - n := by
  simpa only [Int.cast_neg, sub_eq_add_neg] using f.add_int x (-n)

theorem on_unit {f : Lift} (h : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ f x ∧ f x ≤ 1 := by
  have hf : f 1 = 1 := by simpa [h] using f.add_one 0
  exact ⟨h ▸ f.mono hx, hf ▸ f.mono hy⟩

end Lift
end OrderT
