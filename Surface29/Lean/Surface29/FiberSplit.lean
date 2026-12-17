import Problem

/-! An explicit semidirect product, including the normal form and exactness. -/
set_option autoImplicit false
namespace Surface29.Fiber

variable {F B : Type} [Group F] [Group B]

@[ext]
structure Split (α : B →* MulAut F) where
  fiber : F
  base : B

namespace Split
variable {α : B →* MulAut F}

def times (x y : Split α) : Split α :=
  ⟨x.fiber * α x.base y.fiber, x.base * y.base⟩

def inverse (x : Split α) : Split α :=
  ⟨α x.base⁻¹ x.fiber⁻¹,x.base⁻¹⟩

instance : Group (Split α) where
  one := ⟨1,1⟩
  mul := times
  inv := inverse
  one_mul x := by
    change times ⟨1,1⟩ x = x
    apply Split.ext <;> simp [times]
  mul_one x := by
    change times x ⟨1,1⟩ = x
    apply Split.ext <;> simp [times]
  mul_assoc x y z := by
    change times (times x y) z = times x (times y z)
    apply Split.ext <;> simp [times, mul_assoc]
  inv_mul_cancel x := by
    change times (inverse x) x = ⟨1,1⟩
    apply Split.ext <;> simp [times,inverse]

@[simp] theorem mul_fiber (x y : Split α) : (x*y).fiber = x.fiber * α x.base y.fiber := rfl
@[simp] theorem mul_base (x y : Split α) : (x*y).base = x.base * y.base := rfl
@[simp] theorem inv_fiber (x : Split α) : x⁻¹.fiber = α x.base⁻¹ x.fiber⁻¹ := rfl
@[simp] theorem inv_base (x : Split α) : x⁻¹.base = x.base⁻¹ := rfl
@[simp] theorem one_fiber : (1 : Split α).fiber = 1 := rfl
@[simp] theorem one_base : (1 : Split α).base = 1 := rfl

variable (α)
def inc : F →* Split α where
  toFun f := ⟨f,1⟩
  map_one' := rfl
  map_mul' x y := by apply Split.ext <;> simp

def sec : B →* Split α where
  toFun b := ⟨1,b⟩
  map_one' := rfl
  map_mul' x y := by apply Split.ext <;> simp

def proj : Split α →* B where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem inc_fiber (f : F) : (inc α f).fiber = f := rfl
@[simp] theorem inc_base (f : F) : (inc α f).base = 1 := rfl
@[simp] theorem sec_fiber (b : B) : (sec α b).fiber = 1 := rfl
@[simp] theorem sec_base (b : B) : (sec α b).base = b := rfl
@[simp] theorem proj_spec (x : Split α) : proj α x = x.base := rfl

theorem inc_injective : Function.Injective (inc α) :=
  fun _ _ h => congrArg fiber h

theorem proj_surjective : Function.Surjective (proj α) := fun b => ⟨sec α b,rfl⟩

theorem conj (b : B) (f : F) : sec α b * inc α f * (sec α b)⁻¹ = inc α (α b f) := by
  apply Split.ext <;> simp

theorem normal (f : F) (b : B) : inc α f * sec α b = ⟨f,b⟩ := by
  apply Split.ext <;> simp

theorem unique : Function.Bijective (fun p : F × B => inc α p.1 * sec α p.2) := by
  constructor
  · rintro ⟨f,b⟩ ⟨g,c⟩ h
    simpa [normal,Prod.mk.injEq,Split.mk.injEq] using h
  · intro x
    exact ⟨(x.fiber,x.base),normal α _ _⟩

theorem exactness (x : Split α) : proj α x = 1 ↔ ∃ f, inc α f = x := by
  constructor
  · intro h
    exact ⟨x.fiber,Split.ext rfl h.symm⟩
  · rintro ⟨f,rfl⟩
    rfl

theorem extension {g h : ℕ} (a : Surface h →* MulAut (Surface g)) : Extension g h (Split a) :=
  ⟨inc a,proj a,inc_injective a,proj_surjective a,exactness a⟩

end Split
end Surface29.Fiber
