import Surface29.FiberBasic

/-!
# The index-four surface in the orbifold group

The quotient by the two signs of c and d has four sheets. A permutation
representation on sheets times the literal genus-four surface group
provides both directions of the identification of the kernel.
-/
set_option autoImplicit false
namespace Surface29.Fiber.Four
abbrev S := Surface 4
abbrev I := Fin 4
abbrev P := I × S
def trans : I → O
  | 0 => 1
  | 1 => c*d
  | 2 => c
  | 3 => d

def X (i : I) : O := trans i * x * (trans i)⁻¹
def Y (i : I) : O := trans i * y * (trans i)⁻¹
def h (i : I) : S := comm (sx 4 i) (sy 4 i)
def U : S := h 0 * h 1

private theorem first : comm (X 0) (Y 0) * comm (X 1) (Y 1) = (c*d)⁻¹ * (c*d)⁻¹ := by
  unfold X Y
  rw [comm_conj, comm_conj]
  simp only [trans, one_mul, inv_one, mul_one]
  have he := e_sq
  change comm x y * c * d * (comm x y * c * d) = 1 at he
  calc
    _ = (comm x y * c * d * (comm x y * c * d)) * ((c*d)⁻¹ * (c*d)⁻¹) := by group
    _ = _ := by rw [he, one_mul]

private theorem second : comm (X 2) (Y 2) * comm (X 3) (Y 3) = (c*d) * (c*d) := by
  have hf := first
  unfold X Y at *
  rw [comm_conj, comm_conj] at hf ⊢
  simp only [trans, one_mul, inv_one, mul_one, mul_inv_rev, inv_d, inv_c] at hf ⊢
  calc
    _ = c * (comm x y * (c * d * comm x y * (d * c))) * c := by
      simp only [mul_assoc, c_sq, mul_one]
    _ = _ := by
      rw [hf]
      simp only [mul_assoc, c_sq, mul_one]

theorem rel : many X Y = 1 := by
  rw [many, show List.finRange 4 = [0,1,2,3] by decide]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [second, ← mul_assoc, first]
  group

def j : S →* O := surfHom X Y rel

@[simp] theorem jx (i : I) : j (sx 4 i) = X i := surfHom_x _ _ _ _
@[simp] theorem jy (i : I) : j (sy 4 i) = Y i := surfHom_y _ _ _ _
theorem jU : j U = (c*d)⁻¹ * (c*d)⁻¹ := by
  simp only [U, h, map_mul, map_comm, jx, jy, first]

private theorem U_rel : U * (h 2 * h 3) = 1 := by
  have hr := surface_rel 4
  rw [many, show List.finRange 4 = [0,1,2,3] by decide] at hr
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hr
  rw [U, mul_assoc]
  exact hr

private theorem h3 : h 3 = (h 2)⁻¹ * U⁻¹ := by
  rw [← mul_inv_rev, inv_eq_of_mul_eq_one_right]
  rw [mul_assoc, U_rel]

def cAct : P → P
  | (0,u) => (2,u)
  | (1,u) => (3,U*u)
  | (2,u) => (0,u)
  | (3,u) => (1,U⁻¹*u)
def dAct : P → P
  | (0,u) => (3,u)
  | (1,u) => (2,u)
  | (2,u) => (1,u)
  | (3,u) => (0,u)

theorem cc : Function.Involutive cAct := by
  rintro ⟨i,u⟩
  fin_cases i <;> simp [cAct]

theorem dd : Function.Involutive dAct := by
  rintro ⟨i,u⟩
  fin_cases i <;> rfl

def C : Equiv.Perm P := ⟨cAct, cAct, cc, cc⟩
def D : Equiv.Perm P := ⟨dAct, dAct, dd, dd⟩

private theorem c_apply (p : P) : C p = cAct p := rfl
private theorem d_apply (p : P) : D p = dAct p := rfl

private theorem e_rel : boundary (diagonal (sx 4)) (diagonal (sy 4)) C D *
    boundary (diagonal (sx 4)) (diagonal (sy 4)) C D = 1 := by
  apply Equiv.Perm.ext
  rintro ⟨i,u⟩
  rw [boundary, diagonal_comm]
  change (diagonal h * C * D * (diagonal h * C * D)) (i,u) = (i,u)
  fin_cases i <;> simp only [Equiv.Perm.mul_apply, c_apply, d_apply, dAct, cAct, diagonal_apply,
    h3, U, mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] <;> rfl

def rho : O →* Equiv.Perm P :=
  hom (diagonal (sx 4)) (diagonal (sy 4)) C D (Equiv.Perm.ext cc) (Equiv.Perm.ext dd) e_rel

@[simp] theorem rho_x : rho x = diagonal (sx 4) := hom_x _ _ _
@[simp] theorem rho_y : rho y = diagonal (sy 4) := hom_y _ _ _
@[simp] theorem rho_c : rho c = C := hom_c _ _ _
@[simp] theorem rho_d : rho d = D := hom_d _ _ _

def decode (p : P) : O := (trans p.1)⁻¹ * j p.2

theorem decode_equiv (s : O) (p : P) : decode (rho s p) = s * decode p := by
  apply equiv_orb (f := decode) (ρ := rho) (σ := leftRegular O) _ _ _ _ s p
  · rintro ⟨i,u⟩
    simp [decode, X, mul_assoc]
  · rintro ⟨i,u⟩
    simp [decode, Y, mul_assoc]
  · rintro ⟨i,u⟩
    fin_cases i <;> simp only [leftRegular_apply, rho_c, c_apply, cAct, decode, trans, jU,
      map_mul, map_inv, mul_inv_rev, inv_c, inv_d, inv_one, one_mul,
      mul_assoc, ← mul_assoc c c, ← mul_assoc d d, c_sq, d_sq]
  · rintro ⟨i,u⟩
    fin_cases i <;> simp only [leftRegular_apply, rho_d, d_apply, dAct, decode, trans,
      mul_inv_rev, inv_c, inv_d, inv_one, one_mul, mul_assoc, ← mul_assoc d d, d_sq]

theorem shift (i : I) (u : S) : rho (trans i) (i,u) = (0,u) := by
  fin_cases i <;> simp only [trans, map_one, Equiv.Perm.one_apply, map_mul, rho_c, rho_d,
    Equiv.Perm.mul_apply, c_apply, d_apply, cAct, dAct] <;> rfl

theorem unshift (i : I) (u : S) : rho (trans i)⁻¹ (0,u) = (i,u) := by
  rw [← shift i u, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Equiv.Perm.one_apply]

theorem on_sheet (v u : S) : rho (j v) (0,u) = (0,v*u) := by
  symm
  apply equiv_surface (f := fun u => ((0:I), u)) (ρ := leftRegular S) (σ := rho.comp j)
    _ _ v u
  · intro i w
    simp only [leftRegular_apply, MonoidHom.comp_apply, jx, X, map_mul,
      Equiv.Perm.mul_apply, unshift, rho_x, diagonal_apply, shift]
  · intro i w
    simp only [leftRegular_apply, MonoidHom.comp_apply, jy, Y, map_mul,
      Equiv.Perm.mul_apply, unshift, rho_y, diagonal_apply, shift]

theorem injective : Function.Injective j := inj_of_sheet j rho 0 on_sheet

theorem vanish (v : S) : signC (j v) = 1 ∧ signD (j v) = 1 := by
  have hc : signC.comp j = 1 := by
    apply surf_ext <;> intro i <;> simp [X,Y,signC]
  have hd : signD.comp j = 1 := by
    apply surf_ext <;> intro i <;> simp [X,Y,signD]
  exact ⟨DFunLike.congr_fun hc v, DFunLike.congr_fun hd v⟩

theorem image (u : O) : (∃ v, j v = u) ↔ signC u = 1 ∧ signD u = 1 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact vanish v
  · intro hu
    obtain ⟨i,v,hiv⟩ : ∃ i v, rho u (0,1) = (i,v) := by
      exact ⟨_,_,Prod.mk.eta.symm⟩
    have hd := decode_equiv u (0,1)
    rw [hiv] at hd
    change (trans i)⁻¹ * j v = u * ((trans 0)⁻¹ * j 1) at hd
    rw [show trans 0 = 1 by rfl, inv_one, map_one, one_mul, mul_one] at hd
    rw [← hd, map_mul, map_mul, (vanish v).1, (vanish v).2] at hu
    have hi : i = 0 := by
      fin_cases i <;> simp [trans, signC, signD] at hu ⊢
    subst i
    exact ⟨v, by simpa [trans] using hd⟩

end Surface29.Fiber.Four
