import Surface29.FiberBasic

/-!
# Changes of the surface basis

A rotation of handles, an interchange within every handle, and a
two-handle slide suffice for the two signs used in our double covers.
We compute precomposition on generators for arbitrary target groups,
which checks inverse substitutions and the changes of signs uniformly.
-/
set_option autoImplicit false
namespace Surface29.Fiber.Change

variable {n : ℕ} {G : Type} [Group G]

abbrev Pairs (g : ℕ) (G : Type) := (Fin g → G) × (Fin g → G)

def values (h : Surface n →* G) : Pairs n G :=
  (fun i => h (sx n i), fun i => h (sy n i))

theorem ext {f h : Surface n →* G} (he : values f = values h) : f = h :=
  surf_ext (congrFun (congrArg Prod.fst he)) (congrFun (congrArg Prod.snd he))

omit [Group G] in
theorem eq_pairs {P Q : Pairs n G}
    (hx : ∀ i, P.1 i = Q.1 i) (hy : ∀ i, P.2 i = Q.2 i) : P = Q :=
  Prod.ext (funext hx) (funext hy)

def valid (P : Pairs n G) : Prop := many P.1 P.2 = 1
def initial (n) : Pairs n (Surface n) := (sx n,sy n)

theorem valid_initial (n) : valid (initial n) := surface_rel n

def assignment (P : Pairs n G) (h : valid P) : Surface n →* G := surfHom _ _ h

theorem val_assign {H : Type} [Group H] (f : G →* H) (P : Pairs n G) (h : valid P) :
    values (f.comp (assignment P h)) = (fun i => f (P.1 i), fun i => f (P.2 i)) := by
  apply eq_pairs
  · intro i
    exact congrArg f (surfHom_x P.1 P.2 h i)
  · intro i
    exact congrArg f (surfHom_y P.1 P.2 h i)

theorem cancel_pair
    (F J : Surface n →* Surface n)
    (H : Pairs n (Surface n) → Pairs n (Surface n))
    (R : Pairs n (Surface n) → Pairs n (Surface n))
    (hf : ∀ f : Surface n →* Surface n, values (f.comp F) = H (values f))
    (hj : ∀ f : Surface n →* Surface n, values (f.comp J) = R (values f))
    (hr : ∀ P : Pairs n (Surface n), H (R P) = P) : J.comp F = MonoidHom.id _ := by
  apply ext
  change values (((MonoidHom.id _).comp J).comp F) = values (MonoidHom.id _)
  rw [hf,hj,hr]

section Rotate
def rollLeft (Z : Fin (n+1) → G) : Fin (n+1) → G :=
  Fin.snoc (fun i => Z i.succ) (Z 0)
def rollRight (Z : Fin (n+1) → G) : Fin (n+1) → G :=
  Fin.cons (Z (Fin.last n)) (fun i => Z i.castSucc)

omit [Group G] in
theorem roll_lr (Z : Fin (n+1) → G) : rollLeft (rollRight Z) = Z := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [rollLeft,rollRight,Fin.snoc_last,Fin.cons_zero]
  · intro j
    simp only [rollLeft,rollRight,Fin.snoc_castSucc,Fin.cons_succ]

omit [Group G] in
theorem roll_rl (Z : Fin (n+1) → G) : rollRight (rollLeft Z) = Z := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [rollLeft,rollRight,Fin.cons_zero,Fin.snoc_last]
  · intro j
    simp only [rollLeft,rollRight,Fin.cons_succ,Fin.snoc_castSucc]

def left (P : Pairs (n+1) G) : Pairs (n+1) G := (rollLeft P.1, rollLeft P.2)
def right (P : Pairs (n+1) G) : Pairs (n+1) G := (rollRight P.1, rollRight P.2)

theorem left_right (P : Pairs (n+1) G) : left (right P) = P := by
  simp only [left,right,roll_lr]
theorem right_left (P : Pairs (n+1) G) : right (left P) = P := by
  simp only [left,right,roll_rl]

theorem many_last (X Y : Fin (n+1) → G) : many X Y =
    many (fun i : Fin n => X i.castSucc) (fun i => Y i.castSucc) *
      comm (X (Fin.last n)) (Y (Fin.last n)) := by
  simp [many,List.finRange_succ_last,Function.comp_def]

theorem left_valid {P : Pairs (n+1) G} (h : valid P) : valid (left P) := by
  unfold valid at *
  rw [many_succ] at h
  rw [many_last]
  simp only [left,rollLeft,Fin.snoc_castSucc,Fin.snoc_last]
  exact mul_eq_one_comm.mp h

theorem right_valid {P : Pairs (n+1) G} (h : valid P) : valid (right P) := by
  unfold valid at *
  rw [many_last] at h
  rw [many_succ]
  simp only [right,rollRight,Fin.cons_zero,Fin.cons_succ]
  exact mul_eq_one_comm.mp h

def L (n : ℕ) := assignment _ (left_valid (valid_initial (n+1)))
def R (n : ℕ) := assignment _ (right_valid (valid_initial (n+1)))

theorem val_L (f : Surface (n+1) →* G) : values (f.comp (L n)) = left (values f) := by
  rw [L, val_assign]
  apply eq_pairs <;> intro i <;> refine Fin.lastCases ?_ ?_ i <;>
    simp [left,rollLeft,values,initial]

theorem val_R (f : Surface (n+1) →* G) : values (f.comp (R n)) = right (values f) := by
  rw [R, val_assign]
  apply eq_pairs <;> intro i <;> refine Fin.cases ?_ ?_ i <;>
    simp [right,rollRight,values,initial]

def rotate (n : ℕ) : MulAut (Surface (n+1)) :=
  (L n).toMulEquiv (R n)
    (cancel_pair _ _ left right val_L val_R left_right)
    (cancel_pair _ _ right left val_R val_L right_left)
end Rotate

section Interchange
def swap (P : Pairs n G) : Pairs n G :=
  (fun i => P.1 i * P.2 i * (P.1 i)⁻¹, fun i => (P.1 i)⁻¹)
def swap' (P : Pairs n G) : Pairs n G :=
  (fun i => (P.2 i)⁻¹, fun i => P.2 i * P.1 i * (P.2 i)⁻¹)

theorem swap_swap' (P : Pairs n G) : swap (swap' P) = P := by
  apply eq_pairs <;> intro i <;> simp [swap,swap',mul_assoc]
theorem swap'_swap (P : Pairs n G) : swap' (swap P) = P := by
  apply eq_pairs <;> intro i <;> simp [swap,swap',mul_assoc]

theorem swap_valid {P : Pairs n G} (h : valid P) : valid (swap P) := by
  unfold valid many
  rw [← h]
  unfold many
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  unfold comm swap
  dsimp only
  group

theorem swap'_valid {P : Pairs n G} (h : valid P) : valid (swap' P) := by
  unfold valid many
  rw [← h]
  unfold many
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  unfold comm swap'
  dsimp only
  group

def J (n : ℕ) := assignment _ (swap_valid (valid_initial n))
def J' (n : ℕ) := assignment _ (swap'_valid (valid_initial n))
theorem val_J (f : Surface n →* G) : values (f.comp (J n)) = swap (values f) := by
  rw [J,val_assign]
  simp [swap,values,initial]
theorem val_J' (f : Surface n →* G) : values (f.comp (J' n)) = swap' (values f) := by
  rw [J',val_assign]
  simp [swap',values,initial]

def interchange (n : ℕ) : MulAut (Surface n) :=
  (J n).toMulEquiv (J' n)
    (cancel_pair _ _ swap swap' val_J val_J' swap_swap')
    (cancel_pair _ _ swap' swap val_J' val_J swap'_swap)
end Interchange

end Surface29.Fiber.Change
