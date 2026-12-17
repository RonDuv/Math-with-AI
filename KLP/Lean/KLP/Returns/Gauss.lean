import KLP.Returns.Shift
import KLP.Spectral.Root

/-! Matrix verification of the fixed-time substitution on the common positive chart. -/
noncomputable section
open KLP.Haar KLP.Spectral
open scoped KLP.Haar.Borel

namespace KLP.Returns

abbrev X (s : ℝ) : G 7 := root (one_ne_zero : (1 : Fin 7) ≠ 0) s

def tailScale (x : Point) (j : Fin 7) : ℝ :=
  Real.exp (height (unpackT.symm (Real.log x.1.1,x.2.1)) j)

theorem chart_diag (x : Point) (j : Fin 7) : (chart x).val j j = tailScale x j := by
  let n := unpackN.symm (x.1.1*x.1.2,x.2.2)
  let t := unpackT.symm (Real.log x.1.1,x.2.1)
  change (unipotent n * a t : P).val j j = _
  rw [Subgroup.coe_mul, diagonal_mul (unipotent n).property.1 (a t).property.1,
    unipotent_diag, one_mul, a_diag]
  rfl

theorem chart_upper (x : Point) (k : Root 7) :
    (chart x).val k.val.1 k.val.2 =
      unpackN.symm (x.1.1*x.1.2,x.2.2) k * tailScale x k.val.2 := by
  let n := unpackN.symm (x.1.1*x.1.2,x.2.2)
  let t := unpackT.symm (Real.log x.1.1,x.2.1)
  change ((unipotent n).val.val * (a t).val.val) k.val.1 k.val.2 = _
  rw [a_val, Matrix.mul_diagonal]
  exact congrArg (· * tailScale x k.val.2) (congrFun (entries_unipotent n) k)

theorem chart_lower (x : Point) {i j : Fin 7} (h : j < i) : (chart x).val i j = 0 :=
  (mem_parabolic _).mp (chart x).property.1 _ _ h

theorem height_0 (t : Weight 7) : height t 0 = t 0 := by
  simp [height, extendWeight]

theorem height_1 (t : Weight 7) : height t 1 = t 1 - t 0 := by
  simp [height, extendWeight]

theorem chart_first (x : Point) (hx : x ∈ good) : (chart x).val 0 0 = x.1.1 := by
  rw [chart_diag, tailScale, height_0, packT_zero, Real.exp_log hx]

theorem chart_second (x : Point) (hx : x ∈ good) :
    (chart x).val 1 1 = Real.exp (x.2.1 0) / x.1.1 := by
  rw [chart_diag, tailScale, height_1, packT_zero, Real.exp_sub, Real.exp_log hx]
  have ht : unpackT.symm (Real.log x.1.1,x.2.1) 1 = x.2.1 0 := packT_succ _ _ 0
  rw [ht]

theorem chart_cross (x : Point) (hx : x ∈ good) :
    (chart x).val 0 1 = crossEntry (arrange x).1 := by
  have h := chart_upper x lead
  rw [← chart_diag, packN_lead] at h
  change (chart x).val 0 1 = x.1.1 * x.1.2 * (chart x).val 1 1 at h
  rw [h, chart_second x hx]
  change _ = x.1.2 * Real.exp (x.2.1 0)
  have hx' : 0 < x.1.1 := hx
  field_simp

theorem extend_tail (a b : ℝ) (t : Heights) (n : ℕ) (hn : 1 < n) :
    extendWeight (unpackT.symm (a,t)) n = extendWeight (unpackT.symm (b,t)) n := by
  cases n with
  | zero => omega
  | succ m =>
    by_cases hm : m < 7 - 1
    · rw [extendWeight, extendWeight, dite_eq_left hm, dite_eq_left hm]
      have hne : (⟨m,hm⟩ : Fin 6) ≠ 0 := by
        intro he
        have h := congrArg Fin.val he
        simp at h
        omega
      let k : Fin 5 := ⟨m - 1, by omega⟩
      have hk : (⟨m,hm⟩ : Fin 6) = k.succ := Fin.ext (by simp [k]; omega)
      rw [hk, packT_succ, packT_succ]
    · simp [extendWeight, hm]

theorem tailScale_shift (x : Point) (v : ℝ) {j : Fin 7} (hj : 1 < j) :
    tailScale (gaussShift v x) j = tailScale x j := by
  have hj' : 1 < j.val := hj
  let a := Real.log (gaussShift v x).1.1
  let b := Real.log x.1.1
  change Real.exp (height (unpackT.symm (a,x.2.1)) j) =
    Real.exp (height (unpackT.symm (b,x.2.1)) j)
  rw [height, height, extend_tail a b _ _ (by omega), extend_tail a b _ _ hj']

theorem chart_static (x : Point) (k : Static) :
    (chart x).val k.val.val.val.1 k.val.val.val.2 =
      x.2.2.1 k * tailScale x k.val.val.val.2 := by
  rw [chart_upper x k.val.val, packN_static]

theorem chart_moving (x : Point) (k : Moving) :
    (chart x).val 1 k.val.val.val.2 =
      x.2.2.2 k * tailScale x k.val.val.val.2 := by
  have h := chart_upper x k.val.val
  rw [moving_fst, packN_moving] at h
  exact h

theorem chart_shift_other (x : Point) (v : ℝ) {i j : Fin 7} (hi : i ≠ 1) (hj : 1 < j) :
    (chart (gaussShift v x)).val i j = (chart x).val i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · let k : Static :=
      ⟨⟨⟨(i,j),h⟩, fun he ↦ hj.ne' (congrArg (fun r : Root 7 ↦ r.val.2) he)⟩, hi⟩
    change (chart (gaussShift v x)).val k.val.val.val.1 k.val.val.val.2 =
      (chart x).val k.val.val.val.1 k.val.val.val.2
    rw [chart_static, chart_static, tailScale_shift x v (j := k.val.val.val.2) hj]
    rfl
  · rw [chart_diag, chart_diag, tailScale_shift x v hj]
  · rw [chart_lower _ h, chart_lower _ h]


theorem chart_shift_moving (x : Point) (v : ℝ) {j : Fin 7} (hj : 1 < j) :
    (chart (gaussShift v x)).val 1 j = (chart x).val 1 j +
      clock v (arrange x).1 x.1.1 * (chart x).val 0 j := by
  let k : Moving :=
    ⟨⟨⟨(1,j),hj⟩, fun he ↦ hj.ne' (congrArg (fun r : Root 7 ↦ r.val.2) he)⟩,
      fun h ↦ h rfl⟩
  have h1 : (chart x).val 1 j = x.2.2.2 k * tailScale x j := chart_moving x k
  have h2 : (chart (gaussShift v x)).val 1 j =
      (x.2.2.2 k + clock v (arrange x).1 x.1.1 * x.2.2.1 (above k)) *
        tailScale (gaussShift v x) j := chart_moving _ k
  have h0 : (chart x).val 0 j = x.2.2.1 (above k) * tailScale x j :=
    chart_static x (above k)
  rw [h2, tailScale_shift x v hj, h1, h0, add_mul, mul_assoc]

theorem clock_mul (v : ℝ) (b : Base) (a : ℝ) (ha : 0 < a) (ha' : 0 < pivot v b a) :
    clock v b a * a = v * (Real.exp (b.2.1 0) / pivot v b a) := by
  unfold clock
  field_simp

theorem clock_diag (v : ℝ) (b : Base) (a : ℝ) (ha : 0 < a) (ha' : 0 < pivot v b a) :
    Real.exp (b.2.1 0) / a + clock v b a * crossEntry b =
      Real.exp (b.2.1 0) / pivot v b a := by
  unfold clock
  field_simp
  unfold pivot
  ring


theorem X_mul (s : ℝ) (g : G 7) (j : Fin 7) :
    (X s * g) 1 j = g 1 j + s * g 0 j :=
  Matrix.transvection_mul_apply_same 1 0 j s g.val

theorem mul_X (s : ℝ) (g : G 7) (i : Fin 7) :
    (g * X s) i 0 = g i 0 + s * g i 1 :=
  Matrix.mul_transvection_apply_same 1 0 i s g.val

theorem X_mul_ne (s : ℝ) (g : G 7) {i : Fin 7} (hi : i ≠ 1) (j : Fin 7) :
    (X s * g) i j = g i j :=
  Matrix.transvection_mul_apply_of_ne 1 0 i j hi s g.val

theorem mul_X_ne (s : ℝ) (g : G 7) (i : Fin 7) {j : Fin 7} (hj : j ≠ 0) :
    (g * X s) i j = g i j :=
  Matrix.mul_transvection_apply_of_ne 1 0 i j hj s g.val

theorem gaussShift_formula (v : ℝ) (x : Point) (hx : x ∈ good)
    (hy : gaussShift v x ∈ good) :
    X (clock v (arrange x).1 x.1.1) * (chart x).val =
      (chart (gaussShift v x)).val * X v := by
  apply Subtype.ext
  ext i j
  by_cases hj : 1 < j
  · rw [mul_X_ne _ _ _ (lt_trans zero_lt_one hj).ne']
    by_cases hi : i = 1
    · subst i
      rw [X_mul, chart_shift_moving x v hj]
    rw [X_mul_ne _ _ hi, chart_shift_other x v hi hj]
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rw [mul_X]
    rcases show i = 0 ∨ i = 1 ∨ 1 < i by omega with rfl | rfl | hi
    · rw [X_mul_ne _ _ zero_ne_one, chart_first _ hx, chart_first _ hy, chart_cross _ hy]
      change x.1.1 = pivot v (arrange x).1 x.1.1 + v * crossEntry (arrange x).1
      unfold pivot
      ring
    · rw [X_mul, chart_lower _ zero_lt_one, chart_lower _ zero_lt_one,
        chart_first _ hx, chart_second _ hy, zero_add, zero_add]
      exact clock_mul v (arrange x).1 x.1.1 hx hy
    · have h := lt_trans zero_lt_one hi
      rw [X_mul_ne _ _ hi.ne', chart_lower _ h, chart_lower _ h, chart_lower _ hi,
        mul_zero, zero_add]
  · rw [mul_X_ne _ _ _ one_ne_zero]
    rcases show i = 0 ∨ i = 1 ∨ 1 < i by omega with rfl | rfl | hi
    · rw [X_mul_ne _ _ zero_ne_one, chart_cross _ hx, chart_cross _ hy]
      rfl
    · rw [X_mul, chart_second _ hx, chart_cross _ hx, chart_second _ hy]
      exact clock_diag v (arrange x).1 x.1.1 hx hy
    · rw [X_mul_ne _ _ hi.ne', chart_lower _ hi, chart_lower _ hi]

end KLP.Returns

