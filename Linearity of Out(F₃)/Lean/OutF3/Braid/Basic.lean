import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The Artin presentation on seven strands, and its quotient by the full twist. -/

namespace OutF3.Braid

/-- Generators with disjoint supports. -/
def Far (i j : Fin 6) : Prop := i.val + 1 < j.val ∨ j.val + 1 < i.val

/-- Generators with adjacent supports. -/
def Near (i j : Fin 6) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

instance (i j : Fin 6) : Decidable (Far i j) := by unfold Far; infer_instance
instance (i j : Fin 6) : Decidable (Near i j) := by unfold Near; infer_instance

theorem Far.symm {i j : Fin 6} (h : Far i j) : Far j i := Or.symm h
theorem Near.symm {i j : Fin 6} (h : Near i j) : Near j i := Or.symm h

open FreeGroup in
inductive Artin : FreeGroup (Fin 6) → Prop where
  | far (i j : Fin 6) (h : Far i j) :
      Artin (of i * of j * (of j * of i)⁻¹)
  | near (i j : Fin 6) (h : Near i j) :
      Artin (of i * of j * of i * (of j * of i * of j)⁻¹)

def rel : Set (FreeGroup (Fin 6)) := {x | Artin x}

abbrev B7 := PresentedGroup rel

def σ (i : Fin 6) : B7 := PresentedGroup.of i

theorem far {i j : Fin 6} (h : Far i j) : σ i * σ j = σ j * σ i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rel)
    (x := FreeGroup.of i * FreeGroup.of j) (y := FreeGroup.of j * FreeGroup.of i)
    (Artin.far i j h)

theorem near {i j : Fin 6} (h : Near i j) : σ i * σ j * σ i = σ j * σ i * σ j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rel)
    (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i)
    (y := FreeGroup.of j * FreeGroup.of i * FreeGroup.of j) (Artin.near i j h)

section Lift
variable {G : Type*} [Group G] (f : Fin 6 → G)
    (hf : ∀ i j, Far i j → f i * f j = f j * f i)
    (hn : ∀ i j, Near i j → f i * f j * f i = f j * f i * f j)

/-- Extend six elements satisfying the braid relations to a homomorphism. -/
def lift : B7 →* G :=
  PresentedGroup.toGroup (f := f) fun _ hr ↦ by
    change Artin _ at hr
    cases hr with
    | far i j h => simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hf i j h, mul_inv_cancel]
    | near i j h => simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hn i j h, mul_inv_cancel]

@[simp] theorem lift_σ (i : Fin 6) : lift f hf hn (σ i) = f i :=
  PresentedGroup.toGroup.of _

end Lift

def rotation : B7 := σ 0 * σ 1 * σ 2 * σ 3 * σ 4 * σ 5

def fullTwist : B7 := rotation ^ 7

abbrev Q7 := B7 ⧸ Subgroup.normalClosure ({fullTwist} : Set B7)

def q7 : B7 →* Q7 := QuotientGroup.mk' _

theorem q7_surjective : Function.Surjective q7 := QuotientGroup.mk'_surjective _

@[simp] theorem q7_twist : q7 fullTwist = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))

end OutF3.Braid
