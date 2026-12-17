import Surface29.CertificateBounds
import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# Arithmetic of the Eisenstein order

This file gives the coefficient-pair operations of the finite checker their
usual commutative ring structure. The norm is the squared complex modulus.
-/
set_option autoImplicit false
namespace Surface29.Certificate

namespace Eis

@[ext] theorem ext {r s : Eis} (hx : r.x = s.x) (hy : r.y = s.y) : r = s := by
  cases r
  cases s
  congr

instance : Zero Eis := ⟨⟨0,0⟩⟩
instance : One Eis := ⟨⟨1,0⟩⟩

theorem zero_x : (0 : Eis).x = 0 := rfl
theorem zero_y : (0 : Eis).y = 0 := rfl
theorem one_x : (1 : Eis).x = 1 := rfl
theorem one_y : (1 : Eis).y = 0 := rfl
theorem add_x (r s : Eis) : (r + s).x = r.x + s.x := rfl
theorem add_y (r s : Eis) : (r + s).y = r.y + s.y := rfl
theorem neg_x (r : Eis) : (-r).x = -r.x := rfl
theorem neg_y (r : Eis) : (-r).y = -r.y := rfl
theorem mul_x (r s : Eis) : (r * s).x = r.x * s.x - r.y * s.y := rfl
theorem mul_y (r s : Eis) : (r * s).y = r.x * s.y + r.y * s.x + r.y * s.y := rfl

instance : CommRing Eis := by
  apply CommRing.ofMinimalAxioms
  all_goals
    intros
    ext <;>
      simp only [zero_x, zero_y, one_x, one_y, add_x, add_y, neg_x, neg_y, mul_x, mul_y] <;>
      ring

@[simp] theorem bar_zero : (0 : Eis).bar = 0 := by decide +kernel
@[simp] theorem bar_one : (1 : Eis).bar = 1 := by decide +kernel
@[simp] theorem bar_bar (r : Eis) : r.bar.bar = r := by
  ext <;> simp [bar]

@[simp] theorem bar_add (r s : Eis) : (r + s).bar = r.bar + s.bar := by
  ext <;> simp only [bar, add_x, add_y] <;> ring

@[simp] theorem bar_neg (r : Eis) : (-r).bar = -r.bar := by
  ext <;> simp only [bar, neg_x, neg_y]; ring

@[simp] theorem bar_sub (r s : Eis) : (r - s).bar = r.bar - s.bar := by
  simp [sub_eq_add_neg]

@[simp] theorem bar_mul (r s : Eis) : (r * s).bar = r.bar * s.bar := by
  ext <;> simp only [bar, mul_x, mul_y] <;> ring

@[simp] theorem bar_const (a : ℤ) : (const a).bar = const a := by simp [bar, const]

theorem const_of_bar {z : Eis} (hz : z.bar = z) : const z.x = z := by
  have hy := congrArg Eis.y hz
  change -z.y = z.y at hy
  ext
  · rfl
  · change 0 = z.y
    omega

theorem const_injective : Function.Injective const :=
  fun _ _ h => congrArg Eis.x h

@[simp] theorem const_zero : const 0 = 0 := rfl
@[simp] theorem const_one : const 1 = 1 := rfl
@[simp] theorem const_add (a b : ℤ) : const (a + b) = const a + const b := rfl
@[simp] theorem const_neg (a : ℤ) : const (-a) = -const a := rfl
@[simp] theorem const_sub (a b : ℤ) : const (a - b) = const a - const b := by
  simp [sub_eq_add_neg]
@[simp] theorem const_mul (a b : ℤ) : const (a * b) = const a * const b := by
  ext <;> simp [const, mul_x, mul_y]

def ofInt : ℤ →+* Eis where
  toFun := const
  map_zero' := const_zero
  map_one' := const_one
  map_add' := const_add
  map_mul' := const_mul

theorem const_eq_cast (a : ℤ) : const a = (a : Eis) := by
  rw [← map_intCast ofInt a, Int.cast_id]
  rfl

theorem const_norm (r : Eis) : const r.norm = r * r.bar := by
  ext <;> simp only [const, norm, mul_x, mul_y, bar] <;> ring

theorem norm_nonneg (r : Eis) : 0 ≤ r.norm :=
  Surface29.Certificate.norm_nonneg r.x r.y

@[simp] theorem norm_zero : (0 : Eis).norm = 0 := rfl
@[simp] theorem norm_one : (1 : Eis).norm = 1 := rfl
@[simp] theorem norm_const (a : ℤ) : (const a).norm = a^2 := by
  simp [norm, const, pow_two]

@[simp] theorem norm_neg (r : Eis) : (-r).norm = r.norm := by
  simp only [norm, neg_x, neg_y]
  ring

@[simp] theorem norm_bar (r : Eis) : r.bar.norm = r.norm := by
  simp only [norm, bar]
  ring

theorem norm_mul (r s : Eis) : (r * s).norm = r.norm * s.norm := by
  apply const_injective
  rw [const_mul, const_norm, const_norm, const_norm, bar_mul]
  ring

theorem norm_eq_zero (r : Eis) : r.norm = 0 ↔ r = 0 := by
  constructor
  · intro h
    unfold norm at h
    have hx : r.x = 0 := by
      nlinarith only [h, sq_nonneg (r.x + r.y), sq_nonneg r.y]
    have hy : r.y = 0 := by
      nlinarith only [h, sq_nonneg (r.x + r.y), sq_nonneg r.x]
    exact ext hx hy
  · rintro rfl
    rfl

theorem norm_pos {r : Eis} (hr : r ≠ 0) : 0 < r.norm :=
  lt_of_le_of_ne r.norm_nonneg (Ne.symm (mt (norm_eq_zero _).mp hr))

/-- 23 is not an Eisenstein norm, by reduction modulo three. -/
theorem norm_ne_23 (r : Eis) : r.norm ≠ 23 := by
  intro h
  let k := (r.x - r.y) / 3
  let t := (r.x - r.y) % 3
  have hxy : r.x = r.y + 3 * k + t := by
    unfold k t
    omega
  have hn : r.norm = 3 * (r.y^2 + 3*k*r.y + t*r.y + 3*k^2 + 2*k*t) + t^2 := by
    unfold norm
    rw [hxy]
    ring
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by unfold t; omega
  rcases ht with e | e | e <;> rw [e] at hn <;> norm_num at hn <;> omega

end Eis
end Surface29.Certificate
