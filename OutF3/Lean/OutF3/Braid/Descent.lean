import OutF3.Braid.Faithful
import OutF3.Wreath.Basic

/-!
# The full-twist quotient as a subgroup of a finite wreath product

The exponent sum of the full twist is 42. Act by translations on the 42
residues. At a residue i, correct the braid label by a power of the full
twist to account for the quotient in Euclidean division of the translated
index by 42. The division identity gives a homomorphism, and its kernel
consists exactly of powers of the full twist.
-/

namespace OutF3.Braid

def exponentHom : B7 →* Multiplicative ℤ :=
  lift (fun _ => Multiplicative.ofAdd 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

def exponent (b : B7) : ℤ := (exponentHom b).toAdd

@[simp] theorem exponent_one : exponent 1 = 0 := by simp [exponent]
@[simp] theorem exponent_mul (a b : B7) : exponent (a * b) = exponent a + exponent b := by
  simp [exponent]
@[simp] theorem exponent_σ (i : Fin 6) : exponent (σ i) = 1 := by
  simp [exponent, exponentHom]
@[simp] theorem exponent_twist : exponent fullTwist = 42 := by
  norm_num [fullTwist, rotation, pow_succ]

namespace Residues

def shift (e : ℤ) (i : Fin 42) : Fin 42 :=
  ⟨((e + i.val) % 42).toNat, by omega⟩

def carry (e : ℤ) (i : Fin 42) : ℤ := (e + i.val) / 42

@[simp] theorem shift_zero (i : Fin 42) : shift 0 i = i := by
  apply Fin.ext
  unfold shift
  simp only
  omega

@[simp] theorem shift_twist (i : Fin 42) : shift 42 i = i := by
  apply Fin.ext
  unfold shift
  simp only
  omega

@[simp] theorem carry_zero (i : Fin 42) : carry 0 i = 0 := by unfold carry; omega
@[simp] theorem carry_twist (i : Fin 42) : carry 42 i = 1 := by unfold carry; omega

theorem shift_add (x y : ℤ) (i : Fin 42) : shift (x + y) i = shift x (shift y i) := by
  apply Fin.ext
  simp only [shift]
  omega

theorem carry_add (x y : ℤ) (i : Fin 42) :
    carry (x + y) i = carry x (shift y i) + carry y i := by
  simp only [carry, shift]
  omega

def perm (e : ℤ) : Equiv.Perm (Fin 42) where
  toFun := shift e
  invFun := shift (-e)
  left_inv i := by rw [← shift_add, neg_add_cancel, shift_zero]
  right_inv i := by rw [← shift_add, add_neg_cancel, shift_zero]

end Residues

open Residues

/-- Track residue and corrected braid at every starting index. -/
def corrected : B7 →* Wreath (Fin 42) B7 where
  toFun b := ⟨perm (exponent b), fun i => b * fullTwist ^ (-carry (exponent b) i)⟩
  map_one' := by
    apply Wreath.ext
    · apply Equiv.Perm.ext; intro i
      change shift (exponent 1) i = i
      simp
    · funext i
      change 1 * fullTwist ^ (-carry (exponent 1) i) = 1
      simp
  map_mul' x y := by
    apply Wreath.ext
    · apply Equiv.Perm.ext; intro i
      change shift (exponent (x * y)) i = shift (exponent x) (shift (exponent y) i)
      rw [exponent_mul, shift_add]
    · funext i
      change x * y * fullTwist ^ (-carry (exponent (x * y)) i) =
        x * fullTwist ^ (-carry (exponent x) (shift (exponent y) i)) *
        (y * fullTwist ^ (-carry (exponent y) i))
      rw [exponent_mul, carry_add, neg_add, zpow_add, mul_assoc x, ← mul_assoc y,
        ((commute_twist y).zpow_right _).eq, mul_assoc, mul_assoc]

@[simp] theorem corrected_twist : corrected fullTwist = 1 := by
  apply Wreath.ext
  · apply Equiv.Perm.ext; intro i
    change shift (exponent fullTwist) i = i
    simp
  · funext i
    change fullTwist * fullTwist ^ (-carry (exponent fullTwist) i) = 1
    simp

theorem corrected_eq_one (b : B7) :
    corrected b = 1 ↔ b ∈ Subgroup.zpowers fullTwist := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · intro h
    have he : b * fullTwist ^ (-carry (exponent b) 0) = 1 :=
      congrArg (fun x : Wreath (Fin 42) B7 => x.f 0) h
    rw [zpow_neg] at he
    exact ⟨_, (mul_inv_eq_one.mp he).symm⟩
  · rintro ⟨n, rfl⟩
    rw [map_zpow, corrected_twist, one_zpow]

def embedQ7 : Q7 →* Wreath (Fin 42) B7 :=
  QuotientGroup.lift _ corrected <|
    Subgroup.normalClosure_le_normal fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact corrected_twist

@[simp] theorem embedQ7_q7 (b : B7) : embedQ7 (q7 b) = corrected b := rfl

theorem embedQ7_injective : Function.Injective embedQ7 := by
  intro x y
  obtain ⟨a, rfl⟩ := q7_surjective x
  obtain ⟨b, rfl⟩ := q7_surjective y
  intro h
  rw [embedQ7_q7, embedQ7_q7] at h
  have he : corrected (a * b⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ((corrected_eq_one _).mp he)
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul, ← hn, map_zpow, q7_twist, one_zpow]

end OutF3.Braid
