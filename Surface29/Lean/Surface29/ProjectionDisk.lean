import Surface29.ProjectionForm

/-!
# Disk inclusions without division

The tests here are homogeneous inequalities on two Eisenstein coordinates.
`WideDisk` has radius 4/5 and `SmallDisk` has radius 79/100. The center and
radius calculations are proved algebraically, including the margin needed to
pass from the moving vectors to the finite graph.
-/
set_option autoImplicit false
namespace Surface29.Certificate

open Eis (const)

theorem Eis.triangle_scaled {a b t : ℤ} (ha : 0 < a) (hb : 0 < b)
    (x y : Eis) (hx : x.norm ≤ a^2 * t) (hy : y.norm ≤ b^2 * t) :
    (x + y).norm ≤ (a + b)^2 * t := by
  have h :
      a * b * (x + y).norm + (const b * x - const a * y).norm =
        (a + b) * (b * x.norm + a * y.norm) := by
    apply const_injective
    simp only [const_add, const_mul, const_norm, bar_sub, bar_mul, bar_add, bar_const]
    ring
  have hu := add_le_add (mul_le_mul_of_nonneg_left hx hb.le) (mul_le_mul_of_nonneg_left hy ha.le)
  have hv := mul_le_mul_of_nonneg_left hu (add_nonneg ha.le hb.le)
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [h, hv, (const b * x - const a * y).norm_nonneg]

def WideDisk (p : Eis) (v : Col) : Prop :=
  25 * (v.p - p * v.q).norm ≤ 16 * v.q.norm

def SmallDisk (p : Eis) (v : Col) : Prop :=
  10000 * (v.p - p * v.q).norm ≤ 6241 * v.q.norm

theorem SmallDisk.wide {p : Eis} {v : Col} (h : SmallDisk p v) : WideDisk p v := by
  unfold SmallDisk at h
  unfold WideDisk
  have hq := v.q.norm_nonneg
  omega

def Margin (g : Mat) (p : Eis) : Prop :=
  2000 < 79 * diskQ g p ∧
  10000 * (diskH g p - const (diskQ g p) * p).norm ≤ (79 * diskQ g p - 2000)^2

private theorem disk_basic (c y u t : Eis) :
    (const 25 * y.bar * u + const 16 * c.bar * t).norm - 400 * (c * u + y * t).norm =
      (25 * y.norm - 16 * c.norm) * (25 * u.norm - 16 * t.norm) := by
  apply Eis.const_injective
  rw [show (400 : ℤ) = 25 * 16 by decide]
  simp only [Eis.const_sub, Eis.const_mul, Eis.const_norm, Eis.bar_mul, Eis.bar_add,
    Eis.bar_const, Eis.bar_bar]
  ring

private theorem disk_shift (g : Mat) (p : Eis) (v : Col) :
    const (diskQ g p) * (g.act v).p - diskH g p * (g.act v).q =
      g.det * (const 25 * (g.c * p + g.d).bar * (v.p - p * v.q) +
        const 16 * g.c.bar * v.q) := by
  simp only [diskQ, diskH, Eis.const_sub, Eis.const_mul, Eis.const_norm, Mat.act, Mat.det]
  ring

theorem disk_identity {g : Mat} (hg : g.det = 1) (p : Eis) (v : Col) :
    (const (diskQ g p) * (g.act v).p - diskH g p * (g.act v).q).norm -
      400 * (g.act v).q.norm =
      diskQ g p * (25 * (v.p - p * v.q).norm - 16 * v.q.norm) := by
  have hy : (g.act v).q = g.c * (v.p - p * v.q) + (g.c * p + g.d) * v.q := by
    unfold Mat.act
    ring
  rw [disk_shift, hg, one_mul, hy, disk_basic]
  rfl

private theorem small_of_bounds {q : ℤ} (hq : 2000 < 79 * q) (x y p h : Eis)
    (hcenter : 10000 * (h - const q * p).norm ≤ (79 * q - 2000)^2)
    (himage : (const q * x - h * y).norm ≤ 400 * y.norm) :
    10000 * (x - p * y).norm ≤ 6241 * y.norm := by
  have hl : (const 100 * (const q * x - h * y)).norm ≤ 2000^2 * y.norm := by
    rw [Eis.norm_mul, Eis.norm_const]
    linarith only [himage]
  have hr : (const 100 * ((h - const q * p) * y)).norm ≤ (79 * q - 2000)^2 * y.norm := by
    rw [Eis.norm_mul, Eis.norm_const, Eis.norm_mul]
    linarith only [mul_le_mul_of_nonneg_right hcenter y.norm_nonneg]
  have hs := Eis.triangle_scaled (a := 2000) (b := 79*q-2000)
    (by decide) (by omega) _ _ hl hr
  have hsum :
      const 100 * (const q * x - h * y) + const 100 * ((h - const q * p) * y) =
        const 100 * (const q * (x - p * y)) := by ring
  rw [hsum, Eis.norm_mul, Eis.norm_const, Eis.norm_mul, Eis.norm_const] at hs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < q by omega))
  linarith only [hs]

theorem Margin.maps {g : Mat} {p : Eis} (h : Margin g p) (hg : g.det = 1)
    {v : Col} (hv : WideDisk p v) : SmallDisk p (g.act v) := by
  apply small_of_bounds h.1 _ _ p _ h.2
  apply sub_nonpos.mp
  rw [disk_identity hg]
  have hp := h.1
  exact mul_nonpos_of_nonneg_of_nonpos (by omega) (sub_nonpos.mpr hv)

def center : Eis := ⟨0,2⟩

set_option maxHeartbeats 1000000 in
theorem triple_margin (i j k : Bool) :
    Margin (block i j k) center ∧ Margin (block i j k).adj 0 := by
  unfold Margin
  cases i <;> cases j <;> cases k <;> decide +kernel

end Surface29.Certificate
