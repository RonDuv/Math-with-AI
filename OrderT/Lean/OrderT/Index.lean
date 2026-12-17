import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.PiLex
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.Group.Int

/-!
# A linearly ordered set with the shear and swap relations

On a pair of integer polynomials, adding X times one polynomial to the other
changes each coefficient only by an earlier coefficient. Hence it preserves
the order obtained by comparing pairs of coefficients from degree zero up.
Evaluating at four realizes the required shear. The sheet number changes
which of the two evaluations is used for each of the two translations.
-/

set_option autoImplicit false
noncomputable section

namespace OrderT
namespace PolyIndex

open Polynomial

structure Pair where
  p : ℤ[X]
  q : ℤ[X]

def row (s : Pair) (n : ℕ) : ℤ ×ₗ ℤ :=
  toLex (s.p.coeff n, s.q.coeff n)

def rows (s : Pair) : Πₗ _n : ℕ, ℤ ×ₗ ℤ := toLex (row s)

theorem rows_injective : Function.Injective rows := by
  rintro ⟨p,q⟩ ⟨p',q'⟩ h
  have hc (n : ℕ) : p.coeff n = p'.coeff n ∧ q.coeff n = q'.coeff n := by
    simpa only [rows, Pi.toLex_apply, row, toLex_inj, Prod.mk.injEq]
      using congrArg (fun r : Πₗ _n : ℕ, ℤ ×ₗ ℤ => r n) h
  exact congrArg₂ Pair.mk (AddMonoidAlgebra.ext (Finsupp.ext fun n => (hc n).1))
    (AddMonoidAlgebra.ext (Finsupp.ext fun n => (hc n).2))

instance : LinearOrder Pair := LinearOrder.lift' rows rows_injective

def shear (k : ℤ) (s : Pair) : Pair :=
  if k % 2 = 0 then ⟨s.p + X * s.q, s.q⟩ else ⟨s.p, s.q + X * s.p⟩

def unshear (k : ℤ) (s : Pair) : Pair :=
  if k % 2 = 0 then ⟨s.p - X * s.q, s.q⟩ else ⟨s.p, s.q - X * s.p⟩

theorem unshear_shear (k : ℤ) (s : Pair) : unshear k (shear k s) = s := by
  by_cases h : k % 2 = 0 <;> simp [shear, unshear, h]

theorem shear_unshear (k : ℤ) (s : Pair) : shear k (unshear k s) = s := by
  by_cases h : k % 2 = 0 <;> simp [shear, unshear, h]

theorem earlier_eq {s t : Pair} {n : ℕ} (h : ∀ j < n, row s j = row t j) :
    (X * s.p).coeff n = (X * t.p).coeff n ∧ (X * s.q).coeff n = (X * t.q).coeff n := by
  cases n with
  | zero => simp
  | succ i =>
    simpa only [row, toLex_inj, Prod.mk.injEq, coeff_X_mul] using h i (Nat.lt_succ_self i)

theorem shear_mono (k : ℤ) : StrictMono (shear k) := by
  intro s t h
  change ∃ n, (∀ i < n, row s i = row t i) ∧ row s n < row t n at h
  rcases h with ⟨n, h, hlt⟩
  refine ⟨n, ?_, ?_⟩
  · intro i hi
    obtain ⟨hp, hq⟩ := earlier_eq (n := i) fun j hj => h j (lt_trans hj hi)
    have he := h i hi
    simp only [row, toLex_inj, Prod.mk.injEq] at he
    change row (shear k s) i = row (shear k t) i
    by_cases hk : k % 2 = 0 <;> simp only [shear, hk, ite_true, ite_false, row,
      coeff_add, hp, hq, he.1, he.2]
  · obtain ⟨hp,hq⟩ := earlier_eq h
    change row (shear k s) n < row (shear k t) n
    simp only [row, Prod.Lex.toLex_lt_toLex] at hlt
    by_cases hk : k % 2 = 0 <;> simp only [shear, hk, ite_true, ite_false, row,
      coeff_add, hp, hq, Prod.Lex.toLex_lt_toLex] <;> omega

structure Point where
  sheet : ℤ
  pol : Pair
  height : ℤ

instance : LinearOrder Point :=
  LinearOrder.lift' (fun x : Point => toLex (x.sheet, toLex (x.pol, x.height))) (by
    rintro ⟨k,s,x⟩ ⟨l,t,y⟩
    simp only [toLex_inj, Prod.mk.injEq, Point.mk.injEq, imp_self])

theorem lt_iff {x y : Point} : x < y ↔
    x.sheet < y.sheet ∨ x.sheet = y.sheet ∧
      (x.pol < y.pol ∨ x.pol = y.pol ∧ x.height < y.height) := by
  change toLex (x.sheet, toLex (x.pol, x.height)) <
    toLex (y.sheet, toLex (y.pol, y.height)) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex]

def slide (f : ℤ → Pair → ℤ) : Equiv.Perm Point where
  toFun x := ⟨x.sheet, x.pol, x.height + f x.sheet x.pol⟩
  invFun x := ⟨x.sheet, x.pol, x.height - f x.sheet x.pol⟩
  left_inv x := by simp
  right_inv x := by simp

def W : Equiv.Perm Point where
  toFun x := ⟨x.sheet, shear x.sheet x.pol, x.height⟩
  invFun x := ⟨x.sheet, unshear x.sheet x.pol, x.height⟩
  left_inv x := by simp [unshear_shear]
  right_inv x := by simp [shear_unshear]

def R : Equiv.Perm Point where
  toFun x := ⟨x.sheet + 1, x.pol, x.height⟩
  invFun x := ⟨x.sheet - 1, x.pol, x.height⟩
  left_inv x := by simp
  right_inv x := by simp

theorem slide_mono (f : ℤ → Pair → ℤ) : StrictMono (slide f) := by
  rintro ⟨k,s,x⟩ ⟨l,t,y⟩ h
  simp only [lt_iff, slide, Equiv.coe_fn_mk] at h ⊢
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact .inl h
  · exact .inr ⟨rfl, .inl h⟩
  · exact .inr ⟨rfl, .inr ⟨rfl, add_lt_add_left h _⟩⟩

theorem W_mono : StrictMono W := by
  rintro ⟨k,s,x⟩ ⟨l,t,y⟩ h
  simp only [lt_iff, W, Equiv.coe_fn_mk] at h ⊢
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact .inl h
  · exact .inr ⟨rfl, .inl (shear_mono k h)⟩
  · exact .inr ⟨rfl, .inr ⟨rfl,h⟩⟩

theorem R_mono : StrictMono R := by
  intro x y h
  simpa [lt_iff, R] using h

def first (k : ℤ) (s : Pair) : ℤ :=
  if k % 2 = 0 then s.p.eval 4 else s.q.eval 4

def second (k : ℤ) (s : Pair) : ℤ :=
  if k % 2 = 0 then s.q.eval 4 else s.p.eval 4

def a := slide first
def b := slide second

theorem first_shear (k : ℤ) (s : Pair) :
    first k (shear k s) = first k s + 4 * second k s := by
  by_cases h : k % 2 = 0 <;> simp [first, second, shear, h]

theorem second_shear (k : ℤ) (s : Pair) : second k (shear k s) = second k s := by
  by_cases h : k % 2 = 0 <;> simp [second, shear, h]

theorem first_succ (k : ℤ) (s : Pair) : first (k + 1) s = second k s := by
  unfold first second
  split <;> split <;> first | rfl | omega

theorem second_succ (k : ℤ) (s : Pair) : second (k + 1) s = first k s := by
  unfold first second
  split <;> split <;> first | rfl | omega

theorem ab : a * b = b * a := by
  apply Equiv.ext
  intro x
  simp only [a, b, slide, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Point.mk.injEq, true_and]
  omega

theorem Wa : W⁻¹ * a * W = a * b ^ 4 := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Equiv.ext
  intro x
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, W, a, b, slide,
    Equiv.coe_fn_mk, first_shear, Point.mk.injEq, true_and]
  omega

theorem Wb : W⁻¹ * b * W = b := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.mul_apply, W, b, slide, Equiv.coe_fn_mk, second_shear]

theorem Ra : R⁻¹ * a * R = b := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.mul_apply, R, a, b, slide, Equiv.coe_fn_mk, first_succ]

theorem Rb : R⁻¹ * b * R = a := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.mul_apply, R, a, b, slide, Equiv.coe_fn_mk, second_succ]

def e : Point := ⟨0, ⟨1,0⟩, 0⟩

theorem a_pow (n : ℕ) : (a ^ n) e = ⟨0, ⟨1,0⟩, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [a, slide, first]

theorem a_injective : Function.Injective (fun n : ℕ => (a ^ n) e) := by
  intro m n h
  simpa only [a_pow, Point.mk.injEq, true_and, Int.ofNat_inj] using h

end PolyIndex

open PolyIndex in
theorem index_exists :
    ∃ (A : Type) (_ : LinearOrder A) (e : A) (a b W R : Equiv.Perm A),
      StrictMono a ∧ StrictMono b ∧ StrictMono W ∧ StrictMono R ∧
      a * b = b * a ∧ W⁻¹ * a * W = a * b ^ 4 ∧ W⁻¹ * b * W = b ∧
      R⁻¹ * a * R = b ∧ R⁻¹ * b * R = a ∧ Function.Injective (fun n : ℕ => (a ^ n) e) :=
  ⟨Point, inferInstance, e, a, b, W, R, slide_mono first, slide_mono second, W_mono, R_mono,
    ab, Wa, Wb, Ra, Rb, a_injective⟩

end OrderT
