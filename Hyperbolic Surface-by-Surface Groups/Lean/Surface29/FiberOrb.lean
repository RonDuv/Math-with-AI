import Problem
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-!
# A presentation for the three-cone torus

The letters c and d encircle the first two cone points. The inverse of
[x,y]cd encircles the last one. We retain the free words until descent
through the order-two relations.
-/
set_option autoImplicit false
namespace Surface29.Fiber

inductive Letter
  | X | Y | C | D
deriving DecidableEq, Repr

def images {G : Type*} (X Y C D : G) : Letter → G
  | .X => X
  | .Y => Y
  | .C => C
  | .D => D

def comm {G : Type*} [Group G] (u v : G) : G := u * v * u⁻¹ * v⁻¹
def boundary {G : Type*} [Group G] (X Y C D : G) : G := comm X Y * C * D

theorem map_comm {G H : Type*} [Group G] [Group H] (f : G →* H)
    (u v : G) : f (comm u v) = comm (f u) (f v) := by
  simp [comm]

abbrev F := FreeGroup Letter
def peripheral : F := boundary (FreeGroup.of .X) (FreeGroup.of .Y)
  (FreeGroup.of .C) (FreeGroup.of .D)
def rels : Set F :=
  {FreeGroup.of .C * FreeGroup.of .C, FreeGroup.of .D * FreeGroup.of .D,
   peripheral * peripheral}
abbrev O := PresentedGroup rels

def x : O := PresentedGroup.of .X
def y : O := PresentedGroup.of .Y
def c : O := PresentedGroup.of .C
def d : O := PresentedGroup.of .D
def e : O := boundary x y c d

theorem c_sq : c * c = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of .C * FreeGroup.of .C) (by simp [rels])
  rw [map_mul] at h
  exact h

theorem d_sq : d * d = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of .D * FreeGroup.of .D) (by simp [rels])
  rw [map_mul] at h
  exact h

theorem e_sq : e * e = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := peripheral * peripheral) (by simp [rels])
  simp only [peripheral, boundary, comm, map_mul, map_inv] at h
  exact h

theorem inv_c : c⁻¹ = c := inv_eq_of_mul_eq_one_right c_sq
theorem inv_d : d⁻¹ = d := inv_eq_of_mul_eq_one_right d_sq
theorem inv_e : e⁻¹ = e := inv_eq_of_mul_eq_one_right e_sq

section Lift
variable {G : Type*} [Group G] {X Y C D : G}
variable (hc : C*C = 1) (hd : D*D = 1) (he : boundary X Y C D * boundary X Y C D = 1)

def hom (X Y C D : G) (hc : C*C = 1) (hd : D*D = 1)
    (he : boundary X Y C D * boundary X Y C D = 1) : O →* G :=
  PresentedGroup.toGroup (f := images X Y C D) (by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl
    · simpa only [map_mul, FreeGroup.lift_apply_of, images] using hc
    · simpa only [map_mul, FreeGroup.lift_apply_of, images] using hd
    · simpa only [peripheral, boundary, comm, map_mul, map_inv,
        FreeGroup.lift_apply_of, images] using he)

@[simp] theorem hom_x : hom X Y C D hc hd he x = X := PresentedGroup.toGroup.of _
@[simp] theorem hom_y : hom X Y C D hc hd he y = Y := PresentedGroup.toGroup.of _
@[simp] theorem hom_c : hom X Y C D hc hd he c = C := PresentedGroup.toGroup.of _
@[simp] theorem hom_d : hom X Y C D hc hd he d = D := PresentedGroup.toGroup.of _

theorem hom_ext {f g : O →* G} (hx : f x = g x) (hy : f y = g y)
    (hc : f c = g c) (hd : f d = g d) : f = g := by
  apply PresentedGroup.ext
  intro i
  cases i <;> assumption
end Lift

theorem aut_ext {f g : MulAut O} (hx : f x = g x) (hy : f y = g y)
    (hc : f c = g c) (hd : f d = g d) : f = g := by
  have h : f.toMonoidHom = g.toMonoidHom := hom_ext hx hy hc hd
  exact MulEquiv.ext (fun u => DFunLike.congr_fun h u)

theorem sq_conj {G : Type*} [Group G] {u : G} (hu : u*u = 1) (v : G) :
    v*u*v⁻¹ * (v*u*v⁻¹) = 1 := by
  rw [show v*u*v⁻¹ * (v*u*v⁻¹) = v*(u*u)*v⁻¹ by group, hu]
  simp

/-- Substitutions fixing c and conjugating d and the third peripheral word. -/
def subst (X Y D r s : O) (hd : D = r*d*r⁻¹)
    (he : boundary X Y c D = s*e*s⁻¹) : O →* O :=
  hom X Y c D c_sq (by rw [hd]; exact sq_conj d_sq r) (by rw [he]; exact sq_conj e_sq s)

@[simp] theorem subst_x (X Y D r s : O) (hd he) : subst X Y D r s hd he x = X := hom_x _ _ _
@[simp] theorem subst_y (X Y D r s : O) (hd he) : subst X Y D r s hd he y = Y := hom_y _ _ _
@[simp] theorem subst_c (X Y D r s : O) (hd he) : subst X Y D r s hd he c = c := hom_c _ _ _
@[simp] theorem subst_d (X Y D r s : O) (hd he) : subst X Y D r s hd he d = D := hom_d _ _ _

end Surface29.Fiber
