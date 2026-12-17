import OutF3.Nielsen.Basic

/-! Elementary Nielsen moves and their presentation relations. -/

set_option autoImplicit false

namespace OutF3.Nielsen

theorem letter_ne {x y : Letter} (h : x.1 ≠ y.1) : x ≠ y := fun e => h (congrArg Prod.fst e)

theorem letter_cases_at (u x : Letter) : u = x ∨ u = bar x ∨ u.1 ≠ x.1 := by
  by_cases h : u.1 = x.1
  · exact (eq_or_eq_bar h).imp_right Or.inl
  · exact Or.inr (Or.inr h)

private def eWord (x y u : Letter) : W :=
  if u = x then (gen y)⁻¹ * gen x else
  if u = bar x then (gen x)⁻¹ * gen y else gen u

private theorem eWord_bar (x y u : Letter) : eWord x y (bar u) = (eWord x y u)⁻¹ := by
  rcases letter_cases_at u x with rfl | rfl | h
  · simp [eWord]
  · simp [eWord]
  · have h₁ : u ≠ bar x := letter_ne h
    have h₂ : bar u ≠ x := letter_ne h
    simp [eWord, letter_ne h, h₁, h₂]

private def eEnd (x y : Letter) : W →* W := FreeGroup.lift (fun i => eWord x y (pos i))

private theorem eEnd_gen (x y u : Letter) : eEnd x y (gen u) = eWord x y u :=
  map_gen_lift (eWord x y) (eWord_bar x y) u

private theorem eEnd_self (x y : Letter) : eEnd x y (gen x) = (gen y)⁻¹ * gen x := by
  rw [eEnd_gen]
  simp [eWord]

private theorem eEnd_other {x u : Letter} (h : u.1 ≠ x.1) (y : Letter) :
    eEnd x y (gen u) = gen u := by
  have hb : u ≠ bar x := letter_ne h
  simp [eEnd_gen, eWord, letter_ne h, hb]

private theorem eEnd_comp {x y : Letter} (h : x.1 ≠ y.1) :
    (eEnd x (bar y)).comp (eEnd x y) = MonoidHom.id W := by
  have hx : eEnd x (bar y) (eEnd x y (gen x)) = gen x := by
    rw [eEnd_self, map_mul, map_inv, eEnd_other h.symm, eEnd_self]
    simp
  apply FreeGroup.ext_hom
  intro i
  change eEnd x (bar y) (eEnd x y (gen (pos i))) = gen (pos i)
  rcases letter_cases_at (pos i) x with hh | hh | hh
  · rw [hh, hx]
  · rw [hh, gen_bar, map_inv, map_inv, hx]
  · rw [eEnd_other hh, eEnd_other hh]

/-- For distinct coordinates, replace the oriented letter x by y⁻¹x.
For convenience a move on the same coordinate is defined as the identity. -/
def E (x y : Letter) : MulAut W :=
  if h : x.1 ≠ y.1 then
    (eEnd x y).toMulEquiv (eEnd x (bar y)) (eEnd_comp h)
      (by simpa only [bar_bar] using eEnd_comp (x := x) (y := bar y) h)
  else 1

@[simp] theorem E_invalid {x y : Letter} (h : x.1 = y.1) : E x y = 1 := by simp [E, h]

theorem E_self {x y : Letter} (h : x.1 ≠ y.1) :
    E x y (gen x) = (gen y)⁻¹ * gen x := by
  rw [E, dite_eq_left h]
  exact eEnd_self _ _

theorem E_bar {x y : Letter} (h : x.1 ≠ y.1) :
    E x y (gen (bar x)) = (gen x)⁻¹ * gen y := by
  rw [gen_bar, map_inv, E_self h, mul_inv_rev, inv_inv]

theorem E_other {x u : Letter} (h : u.1 ≠ x.1) (y : Letter) : E x y (gen u) = gen u := by
  by_cases hv : x.1 ≠ y.1
  · rw [E, dite_eq_left hv]
    exact eEnd_other h y
  · rw [E, dite_eq_right hv]
    rfl

theorem E_inv (x y : Letter) : E x (bar y) = (E x y)⁻¹ := by
  by_cases hv : x.1 ≠ y.1
  · rw [E, dite_eq_left (show x.1 ≠ (bar y).1 from hv), E, dite_eq_left hv]
    apply MulEquiv.toMonoidHom_injective
    rfl
  · simp [E, hv]

private def swapLetters (x y : Letter) : Equiv.Perm Letter :=
  Equiv.swap x y * Equiv.swap (bar x) (bar y)

private theorem swap_x {x y : Letter} (h : x.1 ≠ y.1) : swapLetters x y x = y := by
  have h' : x ≠ bar y := letter_ne h
  simp [swapLetters, Equiv.swap_apply_of_ne_of_ne (ne_bar x) h']

private theorem swap_y {x y : Letter} (h : x.1 ≠ y.1) : swapLetters x y y = x := by
  have h' : y ≠ bar x := letter_ne h.symm
  simp [swapLetters, Equiv.swap_apply_of_ne_of_ne h' (ne_bar y)]

private theorem swap_bar_x {x y : Letter} (h : x.1 ≠ y.1) :
    swapLetters x y (bar x) = bar y := by
  have h' : bar y ≠ x := letter_ne h.symm
  simp [swapLetters, Equiv.swap_apply_of_ne_of_ne h' (bar_ne y)]

private theorem swap_bar_y {x y : Letter} (h : x.1 ≠ y.1) :
    swapLetters x y (bar y) = bar x := by
  have h' : bar x ≠ y := letter_ne h
  simp [swapLetters, Equiv.swap_apply_of_ne_of_ne (bar_ne x) h']

private theorem swap_other {x y u : Letter} (hx : u.1 ≠ x.1) (hy : u.1 ≠ y.1) :
    swapLetters x y u = u := by
  have hx' : u ≠ bar x := letter_ne hx
  have hy' : u ≠ bar y := letter_ne hy
  rw [swapLetters, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx' hy',
    Equiv.swap_apply_of_ne_of_ne (letter_ne hx) (letter_ne hy)]

private theorem swap_signed {x y : Letter} (h : x.1 ≠ y.1) : swapLetters x y ∈ S := by
  intro u
  rcases letter_cases_at u x with rfl | rfl | hx
  · rw [swap_x h, swap_bar_x h]
  · rw [bar_bar, swap_x h, swap_bar_x h, bar_bar]
  rcases letter_cases_at u y with rfl | rfl | hy
  · rw [swap_y h, swap_bar_y h]
  · rw [bar_bar, swap_y h, swap_bar_y h, bar_bar]
  · rw [swap_other hx hy, swap_other (u := bar u) hx hy]

/-- For distinct coordinates rotate x to bar y and y to x. -/
def rot (x y : Letter) : S :=
  if h : x.1 ≠ y.1 then ⟨swapLetters x y, swap_signed h⟩ * flipAt x.1 else 1

theorem rot_x {x y : Letter} (h : x.1 ≠ y.1) : (rot x y).1 x = bar y := by
  rw [rot, dite_eq_left h, act_mul, flipAt_apply, ite_eq_left rfl]
  exact swap_bar_x h

theorem rot_y {x y : Letter} (h : x.1 ≠ y.1) : (rot x y).1 y = x := by
  rw [rot, dite_eq_left h, act_mul, flipAt_apply, ite_eq_right h.symm]
  exact swap_y h

theorem rot_other {x y u : Letter} (hx : u.1 ≠ x.1) (hy : u.1 ≠ y.1) : (rot x y).1 u = u := by
  by_cases h : x.1 ≠ y.1
  · rw [rot, dite_eq_left h, act_mul, flipAt_apply, ite_eq_right hx]
    exact swap_other hx hy
  · rw [rot, dite_eq_right h, act_one]

/-- Finite equations on signed permutations and the 24 oriented elementary moves. -/
structure Relations {G : Type*} [Group G] (s : S →* G) (e : Letter → Letter → G) : Prop where
  inv (x y : Letter) (h : x.1 ≠ y.1) : e x (bar y) = (e x y)⁻¹
  equiv (p : S) (x y : Letter) (h : x.1 ≠ y.1) : s p * e x y = e (p.1 x) (p.1 y) * s p
  independent (x y z t : Letter) (hxz : x.1 ≠ z.1) (hxt : x.1 ≠ t.1)
      (hzy : z.1 ≠ y.1) (hxy : x.1 ≠ y.1) (hzt : z.1 ≠ t.1) : Commute (e x y) (e z t)
  opposite (x y z : Letter) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) :
      Commute (e x y) (e (bar x) z)
  chain (x y z : Letter) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1) :
      e x y * e y z = e y z * e x z * e x y
  chainBar (x y z : Letter) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1) :
      e x y * e (bar y) z = e (bar y) z * e x y * e x (bar z)
  rotate (x y : Letter) (h : x.1 ≠ y.1) :
      e x y * e (bar y) x = e y x * s (rot x y)

end OutF3.Nielsen
