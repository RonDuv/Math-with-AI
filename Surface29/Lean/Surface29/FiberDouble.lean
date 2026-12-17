import Surface29.FiberBasic

/-!
# Double covers in arbitrary genus

The sign supported on the first X generator has kernel isomorphic to
the surface of genus 2g−1. The proof identifies both sheets algebraically
by permutations, with no use of the classification of surfaces.
-/
set_option autoImplicit false
namespace Surface29.Fiber.Double

private theorem diagonal_many {I G : Type*} [Group G] {n : ℕ} (X Y : Fin n → I → G) :
    many (fun i => diagonal (X i)) (fun i => diagonal (Y i)) =
      diagonal (fun j => many (fun i => X i j) (fun i => Y i j)) := by
  induction n with
  | zero =>
    apply Equiv.Perm.ext
    rintro ⟨i,g⟩
    simp [many]
  | succ n ih =>
    rw [many_succ, diagonal_comm, ih (fun i => X i.succ) (fun i => Y i.succ)]
    apply Equiv.Perm.ext
    rintro ⟨i,g⟩
    simp only [Equiv.Perm.mul_apply, diagonal_apply]
    rw [many_succ (fun i => X i _) (fun i => Y i _), mul_assoc]

variable (n : ℕ)

abbrev base := Surface (n+1)
abbrev cover := Surface (n+n+1)
abbrev Pts := Bool × cover n

def X : base n := sx _ 0
def Y : base n := sy _ 0
def U (i : Fin n) : base n := sx _ i.succ
def V (i : Fin n) : base n := sy _ i.succ
def R : base n := many (U n) (V n)

def A : cover n := sx _ 0
def B : cover n := sy _ 0

def lo (i : Fin n) : Fin (n+n+1) := (i.castAdd n).succ
def hi (i : Fin n) : Fin (n+n+1) := (i.natAdd n).succ
def U₀ (i : Fin n) : cover n := sx _ (lo n i)
def U₁ (i : Fin n) : cover n := sx _ (hi n i)
def V₀ (i : Fin n) : cover n := sy _ (lo n i)
def V₁ (i : Fin n) : cover n := sy _ (hi n i)
def P : cover n := many (U₀ n) (V₀ n)
def Q : cover n := many (U₁ n) (V₁ n)

theorem rel : comm (X n) (Y n) * R n = 1 := by
  have h := surface_rel (n+1)
  rw [many_succ] at h
  exact h

theorem move : X n * Y n * (X n)⁻¹ = (R n)⁻¹ * Y n := by
  have h : comm (X n) (Y n) = (R n)⁻¹ := (inv_eq_of_mul_eq_one_left (rel n)).symm
  rw [← h, comm]
  group

theorem upstairs : comm (A n) (B n) * (P n * Q n) = 1 := by
  have h := surface_rel (n+n+1)
  rw [many_succ, many_add (g := n) (n := n)] at h
  exact h

def lift (z : base n) (Z : Fin n → base n) : Fin (n+n+1) → base n :=
  Fin.cons z (Fin.append Z (fun i => X n * Z i * (X n)⁻¹))

@[simp] theorem lift_zero (z Z) : lift n z Z 0 = z := Fin.cons_zero _ _
@[simp] theorem lift_lo (z Z i) : lift n z Z (lo n i) = Z i := by
  rw [lift, lo, Fin.cons_succ, Fin.append_left]
@[simp] theorem lift_hi (z Z i) : lift n z Z (hi n i) = X n * Z i * (X n)⁻¹ := by
  rw [lift, hi, Fin.cons_succ, Fin.append_right]

theorem lifted : many (lift n (X n * X n) (U n)) (lift n (Y n) (V n)) = 1 := by
  rw [many_succ, many_add (g := n) (n := n)]
  simp only [lift, Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, many_conj]
  change comm (X n * X n) (Y n) * (R n * (X n * R n * (X n)⁻¹)) = 1
  have hm := move n
  calc
    _ = X n * (X n * Y n * (X n)⁻¹) * (X n)⁻¹ * (Y n)⁻¹ *
        (R n * (X n * R n * (X n)⁻¹)) := by unfold comm; group
    _ = _ := by
      rw [hm, ← mul_assoc, show X n * ((R n)⁻¹ * Y n) * (X n)⁻¹ =
        X n * (R n)⁻¹ * (X n)⁻¹ * (X n * Y n * (X n)⁻¹) by group, hm]
      group

def j : cover n →* base n := surfHom _ _ (lifted n)
@[simp] theorem jA : j n (A n) = X n * X n := by simp [A,j]
@[simp] theorem jB : j n (B n) = Y n := by simp [B,j]
@[simp] theorem jU₀ (i) : j n (U₀ n i) = U n i := by simp [U₀,j]
@[simp] theorem jV₀ (i) : j n (V₀ n i) = V n i := by simp [V₀,j]
@[simp] theorem jU₁ (i) : j n (U₁ n i) = X n * U n i * (X n)⁻¹ := by simp [U₁,j]
@[simp] theorem jV₁ (i) : j n (V₁ n i) = X n * V n i * (X n)⁻¹ := by simp [V₁,j]
@[simp] theorem jP : j n (P n) = R n := by simp [P,R,map_many]

def switch : Equiv.Perm (Pts n) where
  toFun p := if p.1 then (false,p.2) else (true,A n*p.2)
  invFun p := if p.1 then (false,(A n)⁻¹*p.2) else (true,p.2)
  left_inv := by rintro ⟨b,g⟩; cases b <;> simp
  right_inv := by rintro ⟨b,g⟩; cases b <;> simp

@[simp] theorem switch₀ (g) : switch n (false,g) = (true,A n*g) := rfl
@[simp] theorem switch₁ (g) : switch n (true,g) = (false,g) := rfl
@[simp] theorem switchInv₀ (g) : (switch n)⁻¹ (false,g) = (true,g) := rfl
@[simp] theorem switchInv₁ (g) : (switch n)⁻¹ (true,g) = (false,(A n)⁻¹*g) := rfl

def layerY (b : Bool) := if b then (P n)⁻¹ * B n else B n
def layerU (i : Fin n) (b : Bool) := if b then U₁ n i else U₀ n i
def layerV (i : Fin n) (b : Bool) := if b then V₁ n i else V₀ n i

def rhoX : Fin (n+1) → Equiv.Perm (Pts n) :=
  Fin.cons (switch n) (fun i => diagonal (layerU n i))
def rhoY : Fin (n+1) → Equiv.Perm (Pts n) :=
  Fin.cons (diagonal (layerY n)) (fun i => diagonal (layerV n i))

theorem perm_rel : many (rhoX n) (rhoY n) = 1 := by
  rw [many_succ]
  simp only [rhoX,rhoY,Fin.cons_zero,Fin.cons_succ]
  rw [diagonal_many]
  apply Equiv.Perm.ext
  rintro ⟨b,g⟩
  cases b
  · simp only [comm,Equiv.Perm.one_apply,Equiv.Perm.mul_apply,diagonal_apply,diagonal_inv,
      switchInv₀,switch₁,layerY,layerU,layerV,ite_false,Bool.false_eq_true,ite_true]
    change (false, (P n)⁻¹ * B n * ((B n)⁻¹ * (P n * g))) = (false,g)
    simp [mul_assoc]
  · simp only [comm,Equiv.Perm.one_apply,Equiv.Perm.mul_apply,diagonal_apply,diagonal_inv,
      switchInv₁,switch₀,layerY,layerU,layerV,ite_false,Bool.false_eq_true,ite_true]
    change (true,A n * (B n * ((A n)⁻¹ * (((P n)⁻¹ * B n)⁻¹ * (Q n * g))))) = (true,g)
    have h := upstairs n
    apply congrArg (fun z => (true,z))
    change A n * (B n * ((A n)⁻¹ * (((P n)⁻¹ * B n)⁻¹ * (Q n * g)))) = g
    calc
      _ = comm (A n) (B n) * (P n * Q n) * g := by unfold comm; group
      _ = _ := by rw [h,one_mul]

def rho : base n →* Equiv.Perm (Pts n) := surfHom _ _ (perm_rel n)
@[simp] theorem actX : rho n (X n) = switch n := by simp [rho,X,rhoX]
@[simp] theorem actY : rho n (Y n) = diagonal (layerY n) := by simp [rho,Y,rhoY]
@[simp] theorem actU (i) : rho n (U n i) = diagonal (layerU n i) := by simp [rho,U,rhoX]
@[simp] theorem actV (i) : rho n (V n i) = diagonal (layerV n i) := by simp [rho,V,rhoY]

def decode (p : Pts n) : base n :=
  if p.1 then (X n)⁻¹ * j n p.2 else j n p.2

theorem decode_equiv (s : base n) (p : Pts n) : decode n (rho n s p) = s * decode n p := by
  apply equiv_surface (f := decode n) (ρ := rho n) (σ := leftRegular _) _ _ s p
  · intro i
    refine Fin.cases ?_ ?_ i
    · change ∀ p, decode n (rho n (X n) p) = X n * decode n p
      rintro ⟨b,g⟩
      cases b <;> simp [decode,mul_assoc]
    · intro k
      change ∀ p, decode n (rho n (U n k) p) = U n k * decode n p
      rintro ⟨b,g⟩
      cases b <;> simp [decode,layerU,mul_assoc]
  · intro i
    refine Fin.cases ?_ ?_ i
    · change ∀ p, decode n (rho n (Y n) p) = Y n * decode n p
      rintro ⟨b,g⟩
      cases b <;> simp [decode,layerY]
      rw [← move n]
      group
    · intro k
      change ∀ p, decode n (rho n (V n k) p) = V n k * decode n p
      rintro ⟨b,g⟩
      cases b <;> simp [decode,layerV,mul_assoc]

theorem on_sheet (v u : cover n) : rho n (j n v) (false,u) = (false,v*u) := by
  symm
  apply equiv_surface (f := fun u => (false,u)) (ρ := leftRegular _) (σ := (rho n).comp (j n))
    _ _ v u
  · intro i
    refine Fin.cases ?_ ?_ i
    · change ∀ u, (false,A n*u) = rho n (j n (A n)) (false,u)
      simp
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro l
        change ∀ u, (false,U₀ n l*u) = rho n (j n (U₀ n l)) (false,u)
        simp [layerU]
      · intro l
        change ∀ u, (false,U₁ n l*u) = rho n (j n (U₁ n l)) (false,u)
        intro w
        simp only [jU₁, map_mul, map_inv, actX, actU, Equiv.Perm.mul_apply, switchInv₀,
          diagonal_apply, switch₁, layerU, ite_true]
  · intro i
    refine Fin.cases ?_ ?_ i
    · change ∀ u, (false,B n*u) = rho n (j n (B n)) (false,u)
      simp [layerY]
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro l
        change ∀ u, (false,V₀ n l*u) = rho n (j n (V₀ n l)) (false,u)
        simp [layerV]
      · intro l
        change ∀ u, (false,V₁ n l*u) = rho n (j n (V₁ n l)) (false,u)
        intro w
        simp only [jV₁, map_mul, map_inv, actX, actV, Equiv.Perm.mul_apply, switchInv₀,
          diagonal_apply, switch₁, layerV, ite_true]

theorem injective : Function.Injective (j n) := inj_of_sheet _ (rho n) false (on_sheet n)

def sign : base n →* Bit :=
  surfHom (Fin.cons Bit.odd (fun _ => 1)) (fun _ => 1) (Bit.many_eq _ _)

@[simp] theorem signX : sign n (X n) = .odd := by simp [sign,X]
@[simp] theorem signY : sign n (Y n) = 1 := by simp [sign,Y]
@[simp] theorem signU (i) : sign n (U n i) = 1 := by simp [sign,U]
@[simp] theorem signV (i) : sign n (V n i) = 1 := by simp [sign,V]

theorem vanish (v : cover n) : sign n (j n v) = 1 := by
  have hz : (sign n).comp (j n) = 1 := by
    apply surf_ext
    · intro i
      refine Fin.cases ?_ ?_ i
      · change sign n (j n (A n)) = 1
        simp
      · intro k
        refine Fin.addCases ?_ ?_ k
        · intro l
          change sign n (j n (U₀ n l)) = 1
          simp
        · intro l
          change sign n (j n (U₁ n l)) = 1
          simp
    · intro i
      refine Fin.cases ?_ ?_ i
      · change sign n (j n (B n)) = 1
        simp
      · intro k
        refine Fin.addCases ?_ ?_ k
        · intro l
          change sign n (j n (V₀ n l)) = 1
          simp
        · intro l
          change sign n (j n (V₁ n l)) = 1
          simp
  exact DFunLike.congr_fun hz v

theorem image (u : base n) : (∃ v, j n v = u) ↔ sign n u = 1 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact vanish n v
  · intro hu
    obtain ⟨b,v,hbv⟩ : ∃ b v, rho n u (false,1) = (b,v) := by
      exact ⟨_,_,Prod.mk.eta.symm⟩
    have hd := decode_equiv n u (false,1)
    rw [hbv] at hd
    cases b
    · exact ⟨v, by simpa [decode] using hd⟩
    · have hv : (X n)⁻¹ * j n v = u := by simpa [decode] using hd
      rw [← hv, map_mul, map_inv, signX, vanish, mul_one, Bit.inv] at hu
      exact (Bit.odd_ne hu).elim

end Surface29.Fiber.Double
