import IET35.Base

set_option autoImplicit false
namespace IET35

@[simp] theorem wl_one : wl 1 = 0 := FreeGroup.norm_one

@[simp] theorem wl_of (a : Bool) : wl (FreeGroup.of a) = 1 := FreeGroup.norm_of a

@[simp] theorem wl_inv (u : Word) : wl u⁻¹ = wl u := FreeGroup.norm_inv_eq

theorem wl_mul_le (u v : Word) : wl (u * v) ≤ wl u + wl v :=
  FreeGroup.norm_mul_le u v

theorem wl_pow_le (u : Word) (n : ℕ) : wl (u^n) ≤ n * wl u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (wl_mul_le ..).trans (Nat.add_le_add_right ih _)

theorem wl_mk_le (l : List (Bool × Bool)) : wl (FreeGroup.mk l) ≤ l.length :=
  FreeGroup.norm_mk_le

end IET35
