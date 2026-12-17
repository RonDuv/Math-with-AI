import KLP.Arithmetic.PeriodRing
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Direct proof that the product of two elements of the period order which are
nonzero modulo two is nonzero modulo two. -/
noncomputable section
namespace KLP.Arithmetic
open Module

abbrev RR := ↥R
def period (i : I) : RR := ⟨b i, b_mem i⟩

def cyclic (i : I) : RR →+* RR where
  toFun x := ⟨shift i x.val, shift_mem _ _ x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem cyclic_period (i j : I) : cyclic i (period j) = period (i+j) :=
  Subtype.ext (shift_b _ _)

theorem cyclic_zero (x : RR) : cyclic 0 x = x := by
  apply Subtype.ext
  funext i
  change x.val (i+0) = _
  rw [add_zero]

theorem cyclic_add (i j : I) (x : RR) : cyclic i (cyclic j x) = cyclic (i+j) x := by
  apply Subtype.ext
  funext u
  exact congrArg x.val (add_assoc u i j)

theorem rr_span (x : RR) : ∃ r : I → ℤ, x = ∑ i, r i • period i := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (show x.val ∈ D from x.property)
  refine ⟨r, R.subtype_injective ?_⟩
  rw [map_sum]
  simp only [map_zsmul]
  exact hr.symm

private theorem rr_trace (x : RR) : ∃ n : ℤ, ∑ i, cyclic i x = n := by
  obtain ⟨r,rfl⟩ := rr_span x
  have hp (j : I) : ∑ i, cyclic i (period j) = -1 := by
    simp only [cyclic_period]
    exact (Equiv.sum_comp (Equiv.addRight j) period).trans (by
      apply R.subtype_injective
      rw [map_sum, map_neg, map_one]
      exact sum_b)
  refine ⟨∑ j, -r j, ?_⟩
  simp only [map_sum, map_zsmul, Int.cast_sum, Int.cast_neg]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum, hp, zsmul_eq_mul, mul_neg, mul_one]

def twoIdeal : Ideal RR := Ideal.span {(2 : RR)}
abbrev Residue := RR ⧸ twoIdeal
def reduce : RR →+* Residue := Ideal.Quotient.mk _

theorem reduce_eq_zero (x : RR) : reduce x = 0 ↔ ∃ y : RR, x = 2 * y := by
  rw [reduce, Ideal.Quotient.eq_zero_iff_mem, twoIdeal, Ideal.mem_span_singleton]
  rfl

theorem char_two : (2 : Residue) = 0 := by
  have h : reduce 2 = 0 := (reduce_eq_zero _).mpr ⟨1, (mul_one _).symm⟩
  rw [← one_add_one_eq_two, ← map_one reduce, ← map_add, one_add_one_eq_two]
  exact h

private def sqHom : Residue →+ Residue where
  toFun x := x ^ 2
  map_zero' := zero_pow (by decide : 2 ≠ 0)
  map_add' x y := by rw [add_sq, char_two, zero_mul, zero_mul, add_zero]

private theorem period_square (i : I) :
    reduce (period i) ^ 2 = reduce (cyclic 1 (period i)) := by
  rw [cyclic_period, add_comm (1:I), ← map_pow, ← sub_eq_zero, ← map_sub, reduce_eq_zero]
  refine ⟨-2 * period i - 2 * period (i+1) - 2 * period (i+2) - 2 * period (i+3)
      - period (i+4) - 2 * period (i+5) - 2 * period (i+6), ?_⟩
  apply R.subtype_injective
  simp only [map_sub, map_mul, show R.subtype 2 = (2 : V) from rfl, map_neg, map_pow,
    show ∀ j, R.subtype (period j) = b j from fun _ => rfl]
  have h := bm0 i
  rw [add_zero] at h
  rw [sq, h]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem reduce_square (x : RR) : reduce x ^ 2 = reduce (cyclic 1 x) := by
  obtain ⟨r, rfl⟩ := rr_span x
  change sqHom (reduce _) = _
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : Residue => r i • z) (period_square i)

theorem reduce_iterate (x : RR) (n : ℕ) :
    reduce (cyclic (Fin.ofNat 7 n) x) = reduce x ^ (2^n) := by
  induction n with
  | zero => rw [show Fin.ofNat 7 0 = 0 from rfl, cyclic_zero, pow_zero, pow_one]
  | succ n ih =>
    have he : Fin.ofNat 7 (n+1) = Fin.ofNat 7 n + 1 := by
      apply Fin.ext
      change (n+1)%7 = (n%7+1)%7
      omega
    rw [he, add_comm (Fin.ofNat 7 n), ← cyclic_add, ← reduce_square, ih, pow_succ (2:ℕ) n, pow_mul]

theorem reduce_pow (x : RR) : reduce x ^ 128 = reduce x := by
  have h := reduce_iterate x 7
  rw [show (Fin.ofNat 7 7) = 0 from by decide, cyclic_zero] at h
  exact h.symm

private theorem eq_const (n : ℤ) : (n : Residue) = 0 ∨ (n : Residue) = 1 := by
  have h := congrArg (fun z : ℤ => (z : Residue)) (Int.emod_add_mul_ediv n 2)
  rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, char_two, zero_mul, add_zero] at h
  rw [← h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h'|h' <;> simp [h']

private theorem residue_idempotent (x : RR) (h : reduce x ^ 2 = reduce x) :
    reduce x = 0 ∨ reduce x = 1 := by
  obtain ⟨n, hn⟩ := rr_trace x
  have hi (i : I) : reduce (cyclic i x) = reduce x := by
    have ht (k : ℕ) : reduce x ^ (2^k) = reduce x := by
      induction k with
      | zero => rw [pow_zero, pow_one]
      | succ k ih => rw [pow_succ, pow_mul, ih, h]
    rw [← Fin.ofNat_val_eq_self i, reduce_iterate, ht]
  have he := congrArg reduce hn
  rw [map_sum, map_intCast] at he
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have h7 : (7 : Residue) = 1 := by
    calc
      _ = (2 : Residue) * 3 + 1 := by norm_num
      _ = 1 := by rw [char_two, zero_mul, zero_add]
  rw [show ((7 : ℕ) : Residue) = 1 by simpa using h7, one_mul] at he
  rw [he]
  exact eq_const n

theorem reduce_mul_ne_zero (x y : RR) (hx : reduce x ≠ 0) (hy : reduce y ≠ 0) :
    reduce (x*y) ≠ 0 := by
  have hz : reduce (x^127) * reduce x = reduce x := by
    rw [map_pow, ← pow_succ, reduce_pow]
  have h1 : reduce (x^127) = 1 := by
    have hid : reduce (x^127) ^ 2 = reduce (x^127) := by
      rw [map_pow, ← pow_mul, show 127 * 2 = 128 + 126 by decide, pow_add, reduce_pow,
        ← pow_succ']
    exact (residue_idempotent _ hid).resolve_left fun h0 => hx (by rw [← hz,h0,zero_mul])
  intro he
  apply hy
  rw [← one_mul (reduce y), ← h1, map_pow, show 127 = (126:ℕ)+1 by decide, pow_succ,
    mul_assoc, ← map_mul, he, mul_zero]

end KLP.Arithmetic
