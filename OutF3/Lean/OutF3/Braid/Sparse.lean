import OutF3.Braid.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# Sparse polynomial columns for the Lawrence–Krammer matrices on seven strands

We use the formulas of Krammer, *Braid groups are linear*, Annals of Mathematics
155 (2002), p. 139, with q = 1/2. Multiplying each generator by 128 leaves the
homogeneous Artin relations unchanged and clears all denominators. The parameter
t is denoted z. The basis x_{ij} is indexed by j(j-1)/2+i for 0 ≤ i < j ≤ 6.

A term records a row, a degree and an integral coefficient. The list operations
below are interpreted in any commutative ring, with no uniqueness requirement
on their normal forms. This lets us check short matrix products by reduction.
-/

namespace OutF3.Braid.Krammer

abbrev Row := Fin 21
abbrev Mat (R : Type) := Matrix Row Row R
abbrev Word := List (Fin 6)

def pair (i j : ℕ) : Row := ⟨(j * (j - 1) / 2 + i) % 21, Nat.mod_lt _ (by decide)⟩

def right (r : Row) : ℕ :=
  if r.val < 1 then 1 else if r.val < 3 then 2 else if r.val < 6 then 3 else
  if r.val < 10 then 4 else if r.val < 15 then 5 else 6

def left (r : Row) : ℕ := r.val - right r * (right r - 1) / 2

theorem rows : ∀ r : Row, left r < right r ∧ right r < 7 ∧ pair (left r) (right r) = r := by
  decide +kernel

def simple (k : Fin 6) := pair k.val (k.val + 1)
def long (i j : Fin 6) := pair (min i.val j.val) (max i.val j.val + 1)

structure Term where
  row : Row
  deg : ℕ
  coef : ℤ
  deriving DecidableEq, Repr

def basis (r : Row) : Term := ⟨r, 0, 1⟩

/-- The r-th column of the k-th generator. -/
def col (k : Fin 6) (r : Row) : List Term :=
  let i := left r
  let j := right r
  let a := k.val
  let s := simple k
  let c : ℤ := 2 ^ (5 - (a - i))
  if i = a ∧ j = a + 1 then [⟨s, 1, 32⟩] else
  if j = a then [⟨r, 0, 64⟩, ⟨pair i (a+1), 0, 64⟩] else
  if j = a + 1 then [⟨pair i a, 0, 128⟩, ⟨s, 1, -c⟩] else
  if i = a then [⟨s, 1, -32⟩, ⟨pair (a+1) j, 0, 64⟩] else
  if i = a + 1 then [⟨pair a j, 0, 128⟩, ⟨r, 0, 64⟩] else
  if i < a ∧ a + 1 < j then [⟨r, 0, 128⟩, ⟨s, 1, c⟩] else [⟨r, 0, 128⟩]

def Term.key (a : Term) := 21 * a.deg + a.row.val

def push (t : Term) : List Term → List Term
  | [] => [t]
  | a :: v =>
    if t.key < a.key then t :: a :: v else
    if t.key = a.key then
      if t.coef + a.coef = 0 then v else ⟨t.row, t.deg, t.coef + a.coef⟩ :: v
    else a :: push t v

def scale (t u : Term) : Term := ⟨u.row, t.deg + u.deg, t.coef * u.coef⟩

def step (k : Fin 6) (v : List Term) : List Term :=
  (v.flatMap fun t => (col k t.row).map (scale t)).foldr push []

def run (w : Word) (r : Row) : List Term := w.foldr step [basis r]

def rot : Word := [0,1,2,3,4,5]

def twist : Word := (List.replicate 7 rot).flatten

section Semantics

variable {R : Type} [CommRing R] (z : R)

def Term.val (t : Term) : R := t.coef * z ^ t.deg

def Term.vec (t : Term) : Row → R := t.val z • Pi.single t.row (1 : R)

def ev : List Term → (Row → R)
  | [] => 0
  | t :: v => t.vec z + ev v

def gen (k : Fin 6) : Mat R := Matrix.of fun i j => ev z (col k j) i

def prod (w : Word) : Mat R := (w.map (gen z)).prod

@[simp] theorem ev_nil : ev z [] = 0 := rfl

@[simp] theorem ev_cons (t : Term) (v : List Term) : ev z (t :: v) = t.vec z + ev z v :=
  rfl

theorem ev_append (v w : List Term) : ev z (v ++ w) = ev z v + ev z w := by
  induction v with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

theorem ev_push (t : Term) (v : List Term) : ev z (push t v) = t.vec z + ev z v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [push]
    split
    · rfl
    split
    · rename_i h
      unfold Term.key at h
      have hd : a.deg = t.deg := by omega
      have hr : a.row = t.row := by apply Fin.ext; omega
      split
      · rename_i hc
        rw [ev_cons, ← add_assoc]
        have hv : t.vec z + a.vec z = 0 := by
          unfold Term.vec Term.val
          rw [hr, hd, ← add_smul, ← add_mul, ← Int.cast_add, hc, Int.cast_zero,
            zero_mul, zero_smul]
        rw [hv, zero_add]
      · rw [ev_cons, ev_cons, ← add_assoc]
        congr 1
        simp only [Term.vec, Term.val, hr, hd, Int.cast_add, add_mul, add_smul]
    · rw [ev_cons, ih, ev_cons, add_left_comm]

theorem ev_fold (v : List Term) : ev z (v.foldr push []) = ev z v := by
  induction v with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, ev_push, ih, ev_cons]

theorem scale_vec (t u : Term) : (scale t u).vec z = t.val z • u.vec z := by
  simp only [scale, Term.vec, Term.val, Int.cast_mul, pow_add, smul_smul]
  congr 1
  ring

theorem ev_scale (t : Term) (v : List Term) :
    ev z (v.map (scale t)) = t.val z • ev z v := by
  induction v with
  | nil => simp
  | cons _ _ ih => simp [scale_vec, ih, smul_add]

open Matrix in
theorem ev_step (k : Fin 6) (v : List Term) :
    ev z (step k v) = gen z k *ᵥ ev z v := by
  unfold step
  rw [ev_fold]
  induction v with
  | nil => simp
  | cons t v ih =>
    rw [List.flatMap_cons, ev_append, ev_scale, ih, ev_cons, mulVec_add, Term.vec,
      mulVec_smul, mulVec_single_one]
    rfl

@[simp] theorem prod_nil : prod z [] = 1 := rfl

@[simp] theorem prod_cons (k : Fin 6) (w : Word) :
    prod z (k :: w) = gen z k * prod z w := rfl

theorem prod_append (v w : Word) : prod z (v ++ w) = prod z v * prod z w := by
  simp [prod]

open Matrix in
theorem ev_run (w : Word) (r : Row) :
    ev z (run w r) = prod z w *ᵥ Pi.single r (1 : R) := by
  induction w with
  | nil => rw [prod_nil, one_mulVec]; simp [run, Term.vec, Term.val, basis]
  | cons i w ih =>
    change ev z (step i (run w r)) = _
    rw [ev_step, ih, mulVec_mulVec, prod_cons]

theorem prod_apply (w : Word) (i j : Row) :
    prod z w i j = ev z (run w j) i := by
  rw [ev_run, Matrix.mulVec_single_one]
  rfl

theorem prod_eq (u v : Word) (h : ∀ r, run u r = run v r) : prod z u = prod z v := by
  ext i j
  rw [prod_apply, prod_apply, h j]

end Semantics

end OutF3.Braid.Krammer
