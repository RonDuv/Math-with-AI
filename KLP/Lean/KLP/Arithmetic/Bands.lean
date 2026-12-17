import KLP.Arithmetic.Order
import KLP.Arithmetic.PeriodRing

/-! Weighted cyclic diagonals of seven by seven real matrices. -/
noncomputable section
namespace KLP.Arithmetic
open Matrix Module
open scoped Matrix.Norms.Elementwise

private theorem root_c : ∃ c : ℝ, 1 < c ∧ c ^ 7 = 2 := by
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    (f := fun t : ℝ => t^7) (by fun_prop)
    (show (2 : ℝ) ∈ Set.Icc (1^7) (2^7) by constructor <;> norm_num)
  refine ⟨c, lt_of_le_of_ne hc.1 ?_, he⟩
  intro h
  subst c
  norm_num at he

def c := root_c.choose
theorem c_gt : 1 < c := root_c.choose_spec.1
theorem c_seven : c^7 = 2 := root_c.choose_spec.2
theorem c_pos : 0 < c := zero_lt_one.trans c_gt
theorem c_ne : c ≠ 0 := c_pos.ne'

def band (k : I) : V →ₗ[ℝ] M where
  toFun x := Matrix.of fun i j => if j = i+k then c^k.val * x i else 0
  map_add' x y := by
    ext i j
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split <;> ring
  map_smul' r x := by
    ext i j
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split <;> ring

def slice (k : I) : M →ₗ[ℝ] V where
  toFun X i := X i (i+k) / c^k.val
  map_add' X Y := by funext i; exact add_div _ _ _
  map_smul' r X := by funext i; exact mul_div_assoc _ _ _

theorem band_apply (k : I) (x : V) (i j : I) :
    band k x i j = if j = i+k then c^k.val * x i else 0 := rfl

theorem slice_apply (k : I) (A : M) (i : I) : slice k A i = A i (i+k) / c^k.val := rfl

theorem slice_band (i j : I) (x : V) :
    slice i (band j x) = if i = j then x else 0 := by
  funext u
  rw [slice_apply, band_apply]
  simp only [add_right_inj]
  split
  · subst j
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ c_ne)
  · exact zero_div _

theorem sum_band (A : M) : ∑ i, band i (slice i A) = A := by
  ext u v
  rw [Matrix.sum_apply, Finset.sum_eq_single (v-u)]
  · rw [band_apply, slice_apply, add_sub_cancel, ite_eq_left rfl, mul_div_cancel₀ _ (pow_ne_zero _ c_ne)]
  · intro i _ hi
    rw [band_apply, ite_eq_right]
    intro h
    apply hi
    rw [h, add_sub_cancel_left]
  · simp

theorem band_mul_apply (i : I) (x : V) (A : M) (u v : I) :
    (band i x * A) u v = c^i.val * x u * A (u+i) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (u+i)]
  · rw [band_apply, ite_eq_left rfl]
  · intro j _ h
    rw [band_apply, ite_eq_right h, zero_mul]
  · simp

theorem mul_band_apply (i : I) (x : V) (A : M) (u v : I) :
    (A * band i x) u v = A u (v-i) * (c^i.val * x (v-i)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (v-i)]
  · rw [band_apply, sub_add_cancel, ite_eq_left rfl]
  · intro j _ h
    rw [band_apply, ite_eq_right, mul_zero]
    intro h'
    apply h
    rw [h', add_sub_cancel_right]
  · simp

def carry (i j : I) : ℤ := if i.val + j.val < 7 then 1 else 2

theorem carry_pow (i j : I) :
    c^i.val * c^j.val = c^(i+j).val * carry i j := by
  have h : (i+j).val = (i.val + j.val) % 7 := rfl
  rw [← pow_add]
  unfold carry
  split
  · have e : i.val+j.val = (i+j).val := by omega
    rw [e, Int.cast_one, mul_one]
  · have e : i.val+j.val = (i+j).val + 7 := by omega
    rw [e, pow_add, c_seven, Int.cast_ofNat]

theorem band_mul (i j : I) (x y : V) :
    band i x * band j y = band (i+j) (carry i j • (x * shift i y)) := by
  ext u v
  rw [band_mul_apply, band_apply, band_apply, add_assoc]
  have hs : (carry i j • (x * shift i y)) u = (carry i j : ℝ) * (x u * y (u+i)) :=
    zsmul_eq_mul _ _
  rw [hs]
  split
  · rw [show c^i.val * x u * (c^j.val * y (u+i)) =
      c^i.val * c^j.val * (x u * y (u+i)) by ring, carry_pow, mul_assoc]
  · rw [mul_zero]

theorem carry_diag (i : I) : carry i (-i) = if i = 0 then 1 else 2 := by
  fin_cases i <;> decide

theorem carry_last (i : I) : carry (i-1) 1 = if i = 0 then 2 else 1 := by
  fin_cases i <;> decide

theorem carry_comm (i j : I) : carry i j = carry j i := by
  unfold carry
  rw [add_comm]

theorem diagonal_product (A B : M) : slice 0 (A * B) =
    ∑ i, carry i (-i) • (slice i A * shift i (slice (-i) B)) := by
  conv_lhs =>
    rw [← sum_band A, ← sum_band B, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single (-i)]
  · rw [band_mul, slice_band, add_neg_cancel, ite_eq_left rfl]
  · intro j _ hj
    rw [band_mul, slice_band, ite_eq_right]
    intro hz
    exact hj (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz.symm))
  · simp

end KLP.Arithmetic
