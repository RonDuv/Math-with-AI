import Surface29.FiberOrb

/-!
# Algebraic tools for the characteristic cover

We use the exact surface presentation of Problem.lean throughout.
The actions below are on a finite set of sheets times a surface group.
-/
set_option autoImplicit false
namespace Surface29.Fiber

section Surface
variable {g n : ℕ} {G H : Type*} [Group G] [Group H]

def sx (g : ℕ) (i : Fin g) : Surface g := PresentedGroup.of (i, false)
def sy (g : ℕ) (i : Fin g) : Surface g := PresentedGroup.of (i, true)

def many (X Y : Fin g → G) : G :=
  ((List.finRange g).map fun i => comm (X i) (Y i)).prod

theorem many_succ (X Y : Fin (g + 1) → G) :
    many X Y = comm (X 0) (Y 0) * many (fun i : Fin g => X i.succ) (fun i => Y i.succ) := by
  simp only [many, List.finRange_succ, List.map_cons, List.map_map, List.prod_cons, Function.comp_def]

private theorem enum_add (g n : ℕ) : List.finRange (g+n) =
    (List.finRange g).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd g) := by
  induction n with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.append_nil]
    exact (List.map_id _).symm
  | succ n ih =>
    change List.finRange ((g+n)+1) = _
    rw [List.finRange_succ_last, ih, List.map_append, List.map_map, List.map_map,
      List.finRange_succ_last (n := n), List.map_append, List.map_map, List.append_assoc]
    rfl

theorem many_add (X Y : Fin (g+n) → G) :
    many X Y =
    many (fun i : Fin g => X (i.castAdd n)) (fun i => Y (i.castAdd n)) *
    many (fun i : Fin n => X (i.natAdd g)) (fun i => Y (i.natAdd g)) := by
  simp only [many, enum_add g n, List.map_append, List.prod_append, List.map_map, Function.comp_def]

theorem map_many (f : G →* H) (X Y : Fin g → G) :
    f (many X Y) = many (fun i => f (X i)) (fun i => f (Y i)) := by
  simp only [many, map_list_prod, List.map_map, Function.comp_def, map_comm]

theorem surface_rel (g : ℕ) : many (sx g) (sy g) = 1 := by
  have h := PresentedGroup.one_of_mem (rels := ({relator g} : Set _)) (x := relator g)
    (by simp)
  change PresentedGroup.mk {relator g} ((List.finRange g).map (handle g)).prod = 1 at h
  rw [map_list_prod] at h
  simp only [List.map_map, Function.comp_def, handle, map_mul, map_inv] at h
  exact h

def surfHom (X Y : Fin g → G) (h : many X Y = 1) : Surface g →* G :=
  PresentedGroup.toGroup (f := fun p : Fin g × Bool => if p.2 then Y p.1 else X p.1) (by
    rintro r (rfl : r = relator g)
    simpa only [relator, handle, map_list_prod, List.map_map, Function.comp_def, map_mul,
      map_inv, FreeGroup.lift_apply_of, Bool.false_eq_true, ite_false, ite_true, many, comm] using h)

@[simp] theorem surfHom_x (X Y : Fin g → G) (h : many X Y = 1) (i : Fin g) :
    surfHom X Y h (sx g i) = X i := PresentedGroup.toGroup.of _
@[simp] theorem surfHom_y (X Y : Fin g → G) (h : many X Y = 1) (i : Fin g) :
    surfHom X Y h (sy g i) = Y i := PresentedGroup.toGroup.of _

theorem surf_ext {f k : Surface g →* G} (hx : ∀ i, f (sx g i) = k (sx g i))
    (hy : ∀ i, f (sy g i) = k (sy g i)) : f = k := by
  apply PresentedGroup.ext
  rintro ⟨i, b⟩
  cases b
  · exact hx i
  · exact hy i

def conjugate (s : G) : G →* G where
  toFun u := s * u * s⁻¹
  map_one' := by simp
  map_mul' := by intros; group

theorem many_conj (s : G) (X Y : Fin g → G) :
    many (fun i => s * X i * s⁻¹) (fun i => s * Y i * s⁻¹) = s * many X Y * s⁻¹ :=
  (map_many (conjugate s) X Y).symm

theorem comm_conj (s X Y : G) :
    comm (s * X * s⁻¹) (s * Y * s⁻¹) = s * comm X Y * s⁻¹ :=
  (map_comm (conjugate s) X Y).symm

end Surface

section Actions
variable {G H I J : Type*} [Group G] [Group H]

def leftRegular (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := by apply Equiv.Perm.ext; intro u; exact one_mul u
  map_mul' := by
    intro u v
    apply Equiv.Perm.ext
    intro w
    exact mul_assoc u v w

@[simp] theorem leftRegular_apply (g x : G) : leftRegular G g x = g * x := rfl

/-- Intertwining two actions is a subgroup condition. -/
def intertwines (f : I → J) (ρ : G →* Equiv.Perm I) (σ : G →* Equiv.Perm J) : Subgroup G where
  carrier := {g | ∀ x, f (ρ g x) = σ g (f x)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb]
  inv_mem' := by
    intro a ha x
    apply (σ a).injective
    rw [← ha, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel,
      map_one, map_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply]

theorem equiv_surface {g : ℕ} {f : I → J}
    {ρ : Surface g →* Equiv.Perm I} {σ : Surface g →* Equiv.Perm J}
    (hx : ∀ i p, f (ρ (sx g i) p) = σ (sx g i) (f p))
    (hy : ∀ i p, f (ρ (sy g i) p) = σ (sy g i) (f p))
    (s : Surface g) : ∀ p, f (ρ s p) = σ s (f p) :=
  PresentedGroup.generated_by _ (intertwines f ρ σ) (by
    rintro ⟨i,b⟩
    cases b
    · exact hx i
    · exact hy i) s

theorem equiv_orb {f : I → J} {ρ : O →* Equiv.Perm I} {σ : O →* Equiv.Perm J}
    (hx : ∀ p, f (ρ x p) = σ x (f p)) (hy : ∀ p, f (ρ y p) = σ y (f p))
    (hc : ∀ p, f (ρ c p) = σ c (f p)) (hd : ∀ p, f (ρ d p) = σ d (f p))
    (s : O) : ∀ p, f (ρ s p) = σ s (f p) :=
  PresentedGroup.generated_by _ (intertwines f ρ σ) (by
    intro i
    cases i
    · exact hx
    · exact hy
    · exact hc
    · exact hd) s

/-- A distinguished sheet with the regular action witnesses injectivity. -/
theorem inj_of_sheet (j : H →* G) (ρ : G →* Equiv.Perm (I × H)) (i : I)
    (h : ∀ u p, ρ (j u) (i,p) = (i,u*p)) : Function.Injective j := by
  intro u v he
  have hs := h u 1
  rw [he, h v 1, mul_one, mul_one] at hs
  exact (congrArg Prod.snd hs).symm

/-- Independent left multiplication on each sheet. -/
def diagonal (a : I → G) : Equiv.Perm (I × G) where
  toFun p := (p.1, a p.1 * p.2)
  invFun p := (p.1, (a p.1)⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem diagonal_apply (a : I → G) (i : I) (u : G) :
    diagonal a (i,u) = (i,a i*u) := rfl

@[simp] theorem diagonal_inv (a : I → G) (i : I) (u : G) :
    (diagonal a)⁻¹ (i,u) = (i,(a i)⁻¹*u) := rfl

theorem diagonal_comm (a b : I → G) :
    comm (diagonal a) (diagonal b) = diagonal (fun i => comm (a i) (b i)) := by
  apply Equiv.Perm.ext
  rintro ⟨i,u⟩
  simp only [comm, Equiv.Perm.mul_apply, diagonal_apply, diagonal_inv, mul_assoc]

end Actions

/-- The sign group written multiplicatively. -/
inductive Bit
  | even | odd
  deriving DecidableEq, Repr

namespace Bit

def xor : Bit → Bit → Bit
  | even, x => x
  | odd, even => odd
  | odd, odd => even

instance : CommGroup Bit where
  one := even
  inv := id
  mul := xor
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  inv_mul_cancel x := by cases x <;> rfl

instance : Fintype Bit := ⟨{even,odd}, by intro x; cases x <;> simp⟩

@[simp] theorem sq (x : Bit) : x*x = 1 := by cases x <;> rfl
@[simp] theorem inv (x : Bit) : x⁻¹ = x := rfl
@[simp] theorem odd_ne : odd ≠ 1 := by intro h; cases h
@[simp] theorem even_eq : even = 1 := rfl
@[simp] theorem conj (x y : Bit) : x * y * x⁻¹ = y := by rw [_root_.mul_comm x, mul_assoc, mul_inv_cancel, mul_one]
@[simp] theorem comm_eq (x y : Bit) : comm x y = 1 := by rw [comm, conj, mul_inv_cancel]
theorem many_eq {g : ℕ} (X Y : Fin g → Bit) : many X Y = 1 := by
  induction g with
  | zero => simp [many]
  | succ g ih => rw [many_succ, comm_eq, one_mul, ih]

def character (X Y C D : Bit) : O →* Bit :=
  hom X Y C D (sq _) (sq _) (sq _)

@[simp] theorem char_x (X Y C D : Bit) : character X Y C D x = X := hom_x _ _ _
@[simp] theorem char_y (X Y C D : Bit) : character X Y C D y = Y := hom_y _ _ _
@[simp] theorem char_c (X Y C D : Bit) : character X Y C D c = C := hom_c _ _ _
@[simp] theorem char_d (X Y C D : Bit) : character X Y C D d = D := hom_d _ _ _

end Bit

def signX := Bit.character .odd 1 1 1
def signY := Bit.character 1 .odd 1 1
def signC := Bit.character 1 1 .odd 1
def signD := Bit.character 1 1 1 .odd

end Surface29.Fiber
