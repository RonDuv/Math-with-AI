import Lengths.Words

/-!
# The bi-infinite lift of a cyclic word

At integer n the outgoing letter is a(n), the incoming letter is a(n−1), and
the isometry of the n-th cell is p(n). In particular p(n+1) = p(n) f(a(n)).
-/
set_option autoImplicit false

noncomputable section

namespace Lengths.Words

private theorem index_lt {w : Word} (h : w ≠ []) (n : ℤ) :
    (n % (w.length : ℤ)).toNat < w.length := by
  have hpos : 0 < (w.length : ℤ) := by exact_mod_cast List.length_pos_iff.mpr h
  have := Int.emod_lt_of_pos n hpos
  omega

def code (w : Word) (h : w ≠ []) (n : ℤ) : Letter :=
  w[(n % (w.length : ℤ)).toNat]'(index_lt h n)

theorem code_periodic (w : Word) (h : w ≠ []) :
    Function.Periodic (code w h) (w.length : ℤ) := by
  intro n
  simp only [code, Int.add_emod_right]

theorem code_nat (w : Word) (h : w ≠ []) {i : ℕ} (hi : i < w.length) :
    code w h i = w[i] := by
  have he : (i : ℤ) % w.length = i := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [code, he, Int.toNat_natCast]

private theorem code_double (w : Word) (h : w ≠ []) (i : ℕ) (hi : i ≤ w.length) :
    code w h i = (w ++ w)[i]'(by
      rw [List.length_append]
      have := List.length_pos_iff.mpr h
      omega) := by
  rcases hi.eq_or_lt with rfl | hi
  · have hp := code_periodic w h 0
    rw [zero_add] at hp
    have hl := List.length_pos_iff.mpr h
    rw [hp, List.getElem_append_right (le_refl w.length)]
    simpa using code_nat w h hl
  · rw [code_nat w h hi, List.getElem_append_left hi]

theorem code_adjacent (w : Word) (h : Cyclic w) (n : ℤ) :
    code w h.1 n ≠ code w h.1 (n + 1) := by
  let k := (n % (w.length : ℤ)).toNat
  have hk : k < w.length := index_lt h.1 n
  have hlen := List.length_pos_iff.mpr h.1
  have hkm : (k : ℤ) = n % (w.length : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have h₀ : code w h.1 k = code w h.1 n := by
    simp only [code, hkm, Int.emod_emod]
  have h₁ : code w h.1 (↑(k + 1 : ℕ)) = code w h.1 (n + 1) := by
    simp only [code, Nat.cast_succ, hkm, Int.emod_add_emod]
  rw [← h₀, ← h₁, code_double w h.1 k hk.le, code_double w h.1 (k + 1) hk]
  exact h.2.getElem k (by rw [List.length_append]; omega)

variable {X : Type} [MetricSpace X]

/-- The product labeling a possibly negative cell. The definition works for arbitrary
isometries. Only the later arithmetic and cancellation arguments require involutions. -/
def cell (f : Letter → Iso X) (a : ℤ → Letter) (n : ℤ) : Iso X :=
  Int.inductionOn' (motive := fun _ => Iso X) n 0 1
    (fun k _ p => p * f (a k)) (fun k _ p => p * (f (a (k - 1)))⁻¹)

@[simp] theorem cell_zero (f : Letter → Iso X) (a : ℤ → Letter) :
    cell f a 0 = 1 := by
  unfold cell
  rw [Int.inductionOn'_self]

theorem cell_succ (f : Letter → Iso X) (a : ℤ → Letter) (n : ℤ) :
    cell f a (n + 1) = cell f a n * f (a n) := by
  by_cases hn : 0 ≤ n
  · unfold cell
    rw [Int.inductionOn'_add_one hn]
  · have he : cell f a ((n + 1) - 1) =
        cell f a (n + 1) * (f (a ((n + 1) - 1)))⁻¹ := by
      unfold cell
      rw [Int.inductionOn'_sub_one (show n + 1 ≤ 0 by omega)]
    rw [add_sub_cancel_right] at he
    rw [he, mul_assoc, inv_mul_cancel, mul_one]

theorem cell_nat (f : Letter → Iso X) (w : Word) (h : w ≠ [])
    (i : ℕ) (hi : i ≤ w.length) :
    cell f (code w h) i = eval f (w.take i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, cell_succ, ih (by omega), code_nat w h hi,
      List.take_add_one, List.getElem?_eq_getElem hi, eval_append]
    simp

theorem cell_period (f : Letter → Iso X) (w : Word) (h : w ≠ []) (n : ℤ) :
    cell f (code w h) (n + (w.length : ℤ)) = eval f w * cell f (code w h) n := by
  induction n using Int.inductionOn' (b := 0) with
  | zero =>
    rw [zero_add, cell_nat f w h _ le_rfl, List.take_length, cell_zero, mul_one]
  | succ k _ ih =>
    rw [add_right_comm, cell_succ, ih, code_periodic w h k, cell_succ, mul_assoc]
  | pred k _ ih =>
    apply mul_right_cancel (b := f (code w h (k - 1)))
    rw [mul_assoc, ← cell_succ, sub_add_cancel,
      ← code_periodic w h (k - 1), ← cell_succ,
      show k - 1 + (w.length : ℤ) + 1 = k + w.length by omega]
    exact ih

end Lengths.Words
