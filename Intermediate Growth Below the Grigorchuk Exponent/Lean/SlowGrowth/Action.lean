import SlowGrowth.Movement

/-! The rooted-tree permutations, multiplication of words, and sections.
Words are read from the head of the list. Lean composes permutations
right to left, so evaluation reverses concatenation. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace SlowGrowth.Path.Track
variable (P : Track)

abbrev Aut := Equiv.Perm (List P.I)

def pin : Cmd → P.I
  | none => P.left
  | some _ => P.last

@[simp] theorem root_pin (a : Cmd) : P.root a (P.pin a) = P.pin a := by
  cases a <;> simp [pin]

theorem root_ne_pin (a : Cmd) {i : P.I} (hi : i ≠ P.pin a) :
    P.root a i ≠ P.pin a := by
  intro h
  exact hi ((P.root a).injective (h.trans (P.root_pin a).symm))

def act (a : Cmd) : List P.I → List P.I
  | [] => []
  | i :: v => P.root a i :: (if i = P.pin a then act a v else v)

theorem act_twice (a : Cmd) (v : List P.I) : P.act a (P.act a v) = v := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    by_cases h : i = P.pin a
    · subst i
      simp [act, ih]
    · simp [act, h, P.root_ne_pin a h]

def gen (a : Cmd) : P.Aut where
  toFun := P.act a
  invFun := P.act a
  left_inv := P.act_twice a
  right_inv := P.act_twice a

@[simp] theorem gen_nil (a : Cmd) : P.gen a [] = [] := rfl

theorem gen_cons (a : Cmd) (i : P.I) (v : List P.I) :
    P.gen a (i :: v) = P.root a i :: (if i = P.pin a then P.gen a v else v) := rfl

@[simp] theorem gen_sq (a : Cmd) : P.gen a * P.gen a = 1 :=
  Equiv.ext (P.act_twice a)

@[simp] theorem gen_inv (a : Cmd) : (P.gen a)⁻¹ = P.gen a := rfl

@[simp] theorem gen_zero : P.gen (some 0) = 1 := by
  apply Equiv.ext
  intro v
  change P.gen (some 0) v = v
  induction v with
  | nil => rfl
  | cons i v ih => simp [gen_cons, ih]

theorem gen_add (g h : H) :
    P.gen (some g) * P.gen (some h) = P.gen (some (g+h)) := by
  apply Equiv.ext
  intro v
  change P.gen (some g) (P.gen (some h) v) = _
  induction v with
  | nil => rfl
  | cons i v ih =>
    by_cases hi : i = P.last
    · subst i
      simp [gen_cons, pin, ih]
    · have ne : P.root (some h) i ≠ P.last := P.root_ne_pin (some h) hi
      simp [gen_cons, pin, hi, ne, root_add]

theorem gen_comm (g h : H) :
    P.gen (some g) * P.gen (some h) = P.gen (some h) * P.gen (some g) := by
  rw [gen_add, gen_add, add_comm]

def ev : List Cmd → P.Aut
  | [] => 1
  | a :: w => ev w * P.gen a

@[simp] theorem ev_nil : P.ev [] = 1 := rfl

theorem ev_cons (a : Cmd) (w : List Cmd) :
    P.ev (a::w) = P.ev w * P.gen a := rfl

@[simp] theorem ev_single (a : Cmd) : P.ev [a] = P.gen a := by
  rw [ev_cons, ev_nil, one_mul]

theorem ev_app (u w : List Cmd) : P.ev (u ++ w) = P.ev w * P.ev u := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.cons_append, ev_cons, ih, mul_assoc]

theorem ev_rev (w : List Cmd) : P.ev w.reverse = (P.ev w)⁻¹ := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [List.reverse_cons, ev_app, ih, ev_single, ev_cons, mul_inv_rev, gen_inv]

@[simp] theorem ev_fixes_nil (w : List Cmd) : P.ev w [] = [] := by
  induction w with
  | nil => rfl
  | cons a u ih => simp [ev_cons, ih]

def record : List Cmd → P.I → List Cmd
  | [], _ => []
  | a :: w, i =>
    if i = P.pin a then a :: record w (P.root a i) else record w (P.root a i)

abbrev headMove := travel P.matching P.U

theorem headMove_cons (a : Cmd) (w : List Cmd) (i : P.I) :
    P.headMove (a::w) i = P.headMove w (P.root a i) := rfl

theorem ev_cons_apply (w : List Cmd) (i : P.I) (v : List P.I) :
    P.ev w (i :: v) = P.headMove w i :: P.ev (P.record w i) v := by
  induction w generalizing i v with
  | nil => rfl
  | cons a w ih =>
    rw [ev_cons, Equiv.Perm.mul_apply, gen_cons, ih, headMove_cons, record]
    by_cases h : i = P.pin a
    · rw [ite_eq_left h, ite_eq_left h, ev_cons, Equiv.Perm.mul_apply]
    · rw [ite_eq_right h, ite_eq_right h]

end SlowGrowth.Path.Track
