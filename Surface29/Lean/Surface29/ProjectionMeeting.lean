import Surface29.ProjectionDisk

/-!
# Small values force the two circle tests

In affine notation the underlying observation is that a point of small
normalized Hermitian value is close to the circle. Here all square roots and
divisions are eliminated. The margin between 79/100 and 4/5 allows us to use
only polynomial inequalities and the integral coefficient bounds.
-/
set_option autoImplicit false
namespace Surface29.Certificate

open Eis (const)

theorem Eis.trace_bound (x y : Eis) :
    (x.norm + y.norm - (x - y).norm)^2 ≤ 4 * x.norm * y.norm := by
  have h : 4 * x.norm * y.norm - (x.norm + y.norm - (x - y).norm)^2 =
      3 * (x.x * y.y - x.y * y.x)^2 := by
    simp only [sub_eq_add_neg, norm, add_x, add_y, neg_x, neg_y]
    ring
  linarith only [h, sq_nonneg (x.x * y.y - x.y * y.x)]

theorem Eis.norm_sum_le (x y : Eis) : (x + y).norm ≤ 2 * (x.norm + y.norm) := by
  have h : (x + y).norm + (x - y).norm = 2 * (x.norm + y.norm) := by
    simp only [sub_eq_add_neg, norm, add_x, add_y, neg_x, neg_y]
    ring
  linarith only [h, (x - y).norm_nonneg]

theorem SmallDisk.norm_le {p : Eis} {v : Col} (hv : SmallDisk p v) (hp : p.norm ≤ 4) :
    v.norm ≤ 11 * v.q.norm := by
  have h := Eis.norm_sum_le (v.p - p * v.q) (p * v.q)
  rw [sub_add_cancel, Eis.norm_mul] at h
  have hpq := mul_le_mul_of_nonneg_right hp v.q.norm_nonneg
  unfold SmallDisk at hv
  unfold Col.norm
  linarith only [hv, h, hpq, v.q.norm_nonneg]

/-- Integer form of the final radial inequality. -/
private theorem scalar_end {a m p : ℤ} (ha : 0 < a) (hp : 0 < p)
    (he : p = 25 * (m + 23) - 16 * a * a)
    (hb : (4 * p + a^2)^2 ≤ (920000 + 200 * a) * m) :
    p^2 ≤ 57500 * m := by
  by_cases h : 25 * m ≤ a * p
  · have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * a by omega)
    linarith only [h1, hb, sq_nonneg (a^2)]
  · have hm : 1 ≤ m := by have h0 := mul_pos ha hp; omega
    have hpa : p < 25 * a := by
      by_contra! hh
      have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ a - 1 by omega)
      linarith only [hu, he, h, sq_nonneg (18 * a - 25)]
    have hs := mul_nonneg (show 0 ≤ 25*a-p by omega) (show 0 ≤ 25*a+p by omega)
    linarith only [hs, he, hp, hm]

/-- Let K be the squared norm of the bottom coordinate, e the value of the
form, m the squared norm of r + a·center, and c the squared error after scaling
by a. The last hypothesis is the trace bound on the two Eisenstein vectors. -/
private theorem scalar_meets {a m K e c : ℤ} (ha : 0 < a) (hm : 0 ≤ m)
    (hK : 0 < K) (he : -K ≤ 200 * e) (he' : 200 * e ≤ K)
    (hc : 10000 * c ≤ 6241 * a^2 * K)
    (ht : (23 * K + a * e + m * K - c)^2 ≤ 4 * (23 * K + a * e) * (m * K)) :
    Meets a m := by
  let p := 25 * (m + 23) - 16 * a * a
  change max p 0 ^ 2 ≤ 57500 * m
  by_cases hp : p ≤ 0
  · rw [max_eq_right hp]
    linarith only [hm]
  have hp' := lt_of_not_ge hp
  rw [max_eq_left hp'.le]
  have hl : (4 * p + a^2) * K ≤ 100 * (23 * K + a * e + m * K - c) := by
    have hl₁ := mul_le_mul_of_nonneg_left he ha.le
    have hl₂ := mul_nonneg (show 0 ≤ a - 1 by omega) (mul_nonneg ha.le hK.le)
    unfold p
    linarith only [hl₁, hl₂, hc, mul_nonneg ha.le hK.le]
  have hl0 : 0 ≤ (4 * p + a^2) * K :=
    mul_nonneg (add_nonneg (by omega) (sq_nonneg a)) hK.le
  have hsq := mul_self_le_mul_self hl0 hl
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' ha.le)
      (mul_nonneg hm hK.le)
  refine scalar_end ha hp' rfl ?_
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hK)
  linarith only [hsq, ht, hu]

theorem Form.Valid.meets {s : Form} (hs : s.Valid) (ha : 0 < s.a)
    {p : Eis} (hp : p.norm ≤ 4) {v : Col} (hv : SmallDisk p v) (hv0 : 0 < v.norm)
    (hval : 2401 * |s.eval v| ≤ v.norm) :
    Meets s.a (s.r + const s.a * p).norm := by
  let x := const s.a * v.p + s.r * v.q
  let y := (s.r + const s.a * p) * v.q
  have htr := Eis.trace_bound x y
  have hx : x.norm = 23 * v.q.norm + s.a * s.eval v := (hs.complete v).trans (add_comm _ _)
  have hy : y.norm = (s.r + const s.a * p).norm * v.q.norm := Eis.norm_mul _ _
  rw [hx, hy] at htr
  have hxy : x - y = const s.a * (v.p - p * v.q) := by
    unfold x y
    ring
  have hc : 10000 * (x - y).norm ≤ 6241 * s.a^2 * v.q.norm := by
    rw [hxy, Eis.norm_mul, Eis.norm_const]
    unfold SmallDisk at hv
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg s.a)]
  have hsize := hv.norm_le hp
  have habs := abs_nonneg (s.eval v)
  apply scalar_meets ha (Eis.norm_nonneg _) _ _ _ hc htr
  · omega
  · have h := neg_le_abs (s.eval v)
    omega
  · have h := le_abs_self (s.eval v)
    omega

theorem Form.Valid.live_of_small {s : Form} (hs : s.Valid) (ha : 0 < s.a)
    {v w : Col} (hv : SmallDisk 0 v) (hw : SmallDisk center w)
    (hv0 : 0 < v.norm) (hw0 : 0 < w.norm)
    (hv' : 2401 * |s.eval v| ≤ v.norm) (hw' : 2401 * |s.eval w| ≤ w.norm) :
    Live s := by
  have h₀ := hs.meets ha (p := 0) (by decide +kernel) hv hv0 hv'
  have h₁ := hs.meets ha (p := center) (by decide +kernel) hw hw0 hw'
  rw [mul_zero, add_zero] at h₀
  have h : (s.r + const s.a * center).norm = N s.x (s.y + 2 * s.a) := by
    simp only [N, Eis.norm, Eis.add_x, Eis.add_y, Eis.mul_x, Eis.mul_y, r, const, center]
    ring
  rw [h] at h₁
  exact ⟨ha, hs, h₀, h₁⟩

end Surface29.Certificate
