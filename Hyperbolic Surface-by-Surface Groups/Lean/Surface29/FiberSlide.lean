import Surface29.FiberChange

/-!
# An adjacent-handle slide

The change of free basis of the first two pairs preserves their
product of commutators. Its action on signs adds the first X coordinate
to the second X coordinate and the second Y coordinate to the first Y.
-/
set_option autoImplicit false
namespace Surface29.Fiber.Change
variable {n : ℕ} {G : Type} [Group G]

def replace (z w : G) (Z : Fin (n+2) → G) : Fin (n+2) → G :=
  Fin.cons z (Fin.cons w (fun i => Z i.succ.succ))

def slide (P : Pairs (n+2) G) : Pairs (n+2) G :=
  let a := P.1 0
  let b := P.2 0
  let c := P.1 (Fin.succ 0)
  let d := P.2 (Fin.succ 0)
  (replace a (c*d⁻¹*c⁻¹*b*a*b⁻¹*c*d) P.1,replace (c*d⁻¹*c⁻¹*b) d P.2)

def slide' (P : Pairs (n+2) G) : Pairs (n+2) G :=
  let a := P.1 0
  let b := P.2 0
  let c := P.1 (Fin.succ 0)
  let d := P.2 (Fin.succ 0)
  (replace a (b*a⁻¹*b⁻¹*c) P.1,replace (b*a⁻¹*b⁻¹*c*d*c⁻¹*b*a) d P.2)

local macro "free_reduce" : tactic =>
  `(tactic| simp -failIfUnchanged only [mul_inv_rev, inv_inv, mul_assoc, one_mul, mul_one,
    inv_one, mul_inv_cancel, inv_mul_cancel, mul_inv_cancel_left, inv_mul_cancel_left])

local macro "pairs_split" : tactic =>
  `(tactic| (apply eq_pairs <;> intro i <;> refine Fin.cases ?_ ?_ i <;>
    (try (intro j; refine Fin.cases ?_ ?_ j)) <;>
    (try intro k) <;>
    simp only [slide,slide',replace,Fin.cons_zero,Fin.cons_succ,initial,values,
      map_mul,map_inv] <;> free_reduce))

theorem slide_slide' (P : Pairs (n+2) G) : slide (slide' P) = P := by pairs_split
theorem slide'_slide (P : Pairs (n+2) G) : slide' (slide P) = P := by pairs_split

private theorem many_two (P : Pairs (n+2) G) : many P.1 P.2 =
    (comm (P.1 0) (P.2 0) * comm (P.1 (Fin.succ 0)) (P.2 (Fin.succ 0))) *
      many (fun i : Fin n => P.1 i.succ.succ) (fun i => P.2 i.succ.succ) := by
  rw [many_succ, many_succ, mul_assoc]

theorem slide_valid {P : Pairs (n+2) G} (h : valid P) : valid (slide P) := by
  unfold valid
  rw [← h,many_two,many_two]
  simp only [slide,replace,Fin.cons_zero,Fin.cons_succ,comm]
  free_reduce

theorem slide'_valid {P : Pairs (n+2) G} (h : valid P) : valid (slide' P) := by
  unfold valid
  rw [← h,many_two,many_two]
  simp only [slide',replace,Fin.cons_zero,Fin.cons_succ,comm]
  free_reduce

def M (n : ℕ) := assignment _ (slide_valid (valid_initial (n+2)))
def M' (n : ℕ) := assignment _ (slide'_valid (valid_initial (n+2)))
theorem val_M (f : Surface (n+2) →* G) : values (f.comp (M n)) = slide (values f) := by
  rw [M,val_assign]
  pairs_split

theorem val_M' (f : Surface (n+2) →* G) : values (f.comp (M' n)) = slide' (values f) := by
  rw [M',val_assign]
  pairs_split

def mix (n : ℕ) : MulAut (Surface (n+2)) :=
  (M n).toMulEquiv (M' n)
    (cancel_pair _ _ slide slide' val_M val_M' slide_slide')
    (cancel_pair _ _ slide' slide val_M' val_M slide'_slide)

end Surface29.Fiber.Change
