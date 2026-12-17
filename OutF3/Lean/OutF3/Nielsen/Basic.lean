import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! Signed letters and permutations of the rank-three free basis. -/

set_option autoImplicit false

namespace OutF3.Nielsen

abbrev Letter := Fin 3 × Bool
abbrev W := FreeGroup (Fin 3)

/-- Positive orientation has Boolean coordinate `true`. -/
def pos (i : Fin 3) : Letter := (i, true)
def bar (x : Letter) : Letter := (x.1, !x.2)
def gen (x : Letter) : W := FreeGroup.mk [x]

@[simp] theorem pos_fst (i : Fin 3) : (pos i).1 = i := rfl
@[simp] theorem bar_fst (x : Letter) : (bar x).1 = x.1 := rfl
@[simp] theorem bar_bar (x : Letter) : bar (bar x) = x := by simp [bar]
@[simp] theorem bar_ne (x : Letter) : bar x ≠ x := by cases x; simp [bar]
@[simp] theorem ne_bar (x : Letter) : x ≠ bar x := (bar_ne _).symm
@[simp] theorem bar_inj {x y : Letter} : bar x = bar y ↔ x = y := by
  simp [bar, Prod.ext_iff]

theorem eq_or_eq_bar {x y : Letter} (h : x.1 = y.1) : x = y ∨ x = bar y := by
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, v⟩
  change i = j at h
  subst j
  cases u <;> cases v <;> simp [bar]

theorem letter_cases (x : Letter) : x = pos x.1 ∨ x = bar (pos x.1) :=
  eq_or_eq_bar rfl

@[simp] theorem gen_pos (i : Fin 3) : gen (pos i) = FreeGroup.of i := rfl
@[simp] theorem gen_bar (x : Letter) : gen (bar x) = (gen x)⁻¹ := rfl
@[simp] theorem toWord_gen (x : Letter) : (gen x).toWord = [x] := rfl
@[simp] theorem gen_ne_one (x : Letter) : gen x ≠ 1 := by
  intro h
  simpa using congrArg FreeGroup.toWord h

theorem gen_injective : Function.Injective gen := by
  intro x y h
  simpa using congrArg FreeGroup.toWord h

theorem ext_aut {f g : MulAut W} (h : ∀ x, f (gen x) = g (gen x)) : f = g := by
  apply MulEquiv.toMonoidHom_injective
  exact FreeGroup.ext_hom _ _ (fun i => h (pos i))

theorem map_gen_lift (f : Letter → W) (h : ∀ x, f (bar x) = (f x)⁻¹) (x : Letter) :
    FreeGroup.lift (fun i => f (pos i)) (gen x) = f x := by
  rcases letter_cases x with hx | hx
  · rw [hx, gen_pos, FreeGroup.lift_apply_of]
  · rw [hx, gen_bar, map_inv, gen_pos, FreeGroup.lift_apply_of, h]

/-- Signed permutations of the basis are precisely the permutations of the
oriented letters commuting with orientation reversal. -/
def S : Subgroup (Equiv.Perm Letter) where
  carrier := {p | ∀ x, p (bar x) = bar (p x)}
  one_mem' := fun _ => rfl
  mul_mem' := fun {p q} hp hq x => (congrArg p (hq x)).trans (hp (q x))
  inv_mem' := by
    intro p hp x
    change p.symm (bar x) = bar (p.symm x)
    apply p.injective
    rw [p.apply_symm_apply, hp, p.apply_symm_apply]

instance signedDecidable : DecidablePred (fun p => p ∈ S) := fun p =>
  inferInstanceAs (Decidable (∀ x, p (bar x) = bar (p x)))

@[simp] theorem act_bar (p : S) (x : Letter) : p.1 (bar x) = bar (p.1 x) := p.2 x
@[simp] theorem act_mul (p q : S) (x : Letter) : (p * q).1 x = p.1 (q.1 x) := rfl
@[simp] theorem act_one (x : Letter) : (1 : S).1 x = x := rfl
@[simp] theorem act_inv_apply (p : S) (x : Letter) : (p⁻¹ : S).1 (p.1 x) = x :=
  p.1.symm_apply_apply x
@[simp] theorem act_apply_inv (p : S) (x : Letter) : p.1 ((p⁻¹ : S).1 x) = x :=
  p.1.apply_symm_apply x

theorem act_fst_iff (p : S) (x y : Letter) :
    (p.1 x).1 = (p.1 y).1 ↔ x.1 = y.1 := by
  constructor
  · intro h
    rcases eq_or_eq_bar h with h | h
    · exact congrArg Prod.fst (p.1.injective h)
    · rw [← act_bar] at h
      have h₁ := p.1.injective h
      simpa only [bar_fst] using congrArg Prod.fst h₁
  · intro h
    rcases eq_or_eq_bar h with h | h <;> simp [h]

private def signedEnd (p : S) : W →* W := FreeGroup.lift (fun i => gen (p.1 (pos i)))

@[simp] private theorem signedEnd_gen (p : S) (x : Letter) :
    signedEnd p (gen x) = gen (p.1 x) :=
  map_gen_lift (fun y => gen (p.1 y)) (fun y => by simp) x

private theorem signedEnd_comp (p : S) :
    (signedEnd p⁻¹).comp (signedEnd p) = MonoidHom.id W := by
  apply FreeGroup.ext_hom
  intro i
  change signedEnd p⁻¹ (signedEnd p (gen (pos i))) = gen (pos i)
  rw [signedEnd_gen, signedEnd_gen, act_inv_apply]

private def signedAut (p : S) : MulAut W :=
  (signedEnd p).toMulEquiv (signedEnd p⁻¹) (signedEnd_comp p)
    (by simpa only [inv_inv] using signedEnd_comp p⁻¹)

/-- The signed-permutation subgroup acting on the free group. -/
def signed : S →* MulAut W where
  toFun := signedAut
  map_one' := by
    apply ext_aut
    intro x
    exact signedEnd_gen 1 x
  map_mul' := by
    intro p q
    apply ext_aut
    intro x
    change signedEnd (p * q) (gen x) = signedEnd p (signedEnd q (gen x))
    rw [signedEnd_gen, signedEnd_gen, signedEnd_gen, act_mul]

@[simp] theorem signed_gen (p : S) (x : Letter) :
    signed p (gen x) = gen (p.1 x) := signedEnd_gen p x

theorem signed_injective : Function.Injective signed := by
  intro p q h
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro x
  apply gen_injective
  rw [← signed_gen, ← signed_gen, h]

/-- Invert just the generator in position `i`. -/
def flipAt (i : Fin 3) : S :=
  let f (x : Letter) := if x.1 = i then bar x else x
  have hf : Function.Involutive f := by
    intro x
    by_cases h : x.1 = i <;> simp [f, h]
  ⟨hf.toPerm, fun x => by
    change f (bar x) = bar (f x)
    simp [f, apply_ite bar]⟩

@[simp] theorem flipAt_apply (i : Fin 3) (x : Letter) :
    (flipAt i).1 x = if x.1 = i then bar x else x := rfl

end OutF3.Nielsen
