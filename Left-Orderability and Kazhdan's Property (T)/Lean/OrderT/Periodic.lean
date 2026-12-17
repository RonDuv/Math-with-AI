import OrderT.Admissible

/-! Bi-Lipschitz periodic extension from a unit interval. -/
set_option autoImplicit false
noncomputable section
namespace OrderT

def periodic (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x - ⌊x-a⌋) + ⌊x-a⌋

variable {a L M : ℝ} {f g : ℝ → ℝ}

theorem reduce_unit (a x : ℝ) : a ≤ x - ⌊x-a⌋ ∧ x - ⌊x-a⌋ ≤ a+1 := by
  constructor <;> linarith [Int.floor_le (x-a), Int.lt_floor_add_one (x-a)]

theorem periodic_shift (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    periodic a f (x+1) = periodic a f x + 1 := by
  unfold periodic
  rw [show x + 1 - a = x - a + 1 by ring, Int.floor_add_one, Int.cast_add, Int.cast_one]
  rw [show x + 1 - ((⌊x-a⌋ : ℝ) + 1) = x - ⌊x-a⌋ by ring, add_assoc]

theorem periodic_eq (hp : f (a+1) = f a + 1) {x : ℝ} (hx : a ≤ x) (hy : x ≤ a+1) :
    periodic a f x = f x := by
  rcases hy.eq_or_lt with e|e
  · subst x
    unfold periodic
    rw [show a+1-a = 1 by ring, Int.floor_one, Int.cast_one, add_sub_cancel_right, hp]
  · have h : ⌊x-a⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    simp [periodic,h]

theorem periodic_bi (hL : 1 ≤ L) (h : OnSeg L a (a+1) f) (hp : f (a+1) = f a + 1) :
    Bi L (periodic a f) := by
  have cell : ∀ (m : ℤ) (x y : ℝ), a + m ≤ x → x ≤ y → y ≤ a + m + 1 →
      Slope L (y-x) (periodic a f y-periodic a f x) := by
    intro m x y ax xy ya
    have hx : a ≤ x-m := by linarith
    have hy : y-m ≤ a+1 := by linarith
    have hxy : x-m ≤ y-m := by linarith
    have rx : periodic a f x = f (x-m)+m := by
      have e := Lift.int_shift (periodic_shift a f) (x-m) m
      rw [sub_add_cancel,periodic_eq hp hx (hxy.trans hy)] at e
      exact e
    have ry : periodic a f y = f (y-m)+m := by
      have e := Lift.int_shift (periodic_shift a f) (y-m) m
      rw [sub_add_cancel,periodic_eq hp (hx.trans hxy) hy] at e
      exact e
    rw [rx,ry,add_sub_add_right_eq_sub]
    simpa only [sub_sub_sub_cancel_right] using h hx hxy hy
  refine ⟨hL, ?_⟩
  intro x y hxy
  let m := ⌊x-a⌋
  let n := ⌊y-a⌋
  obtain ⟨hx,hx'⟩ : a ≤ x-m ∧ x-m ≤ a+1 := reduce_unit a x
  obtain ⟨hy,hy'⟩ : a ≤ y-n ∧ y-n ≤ a+1 := reduce_unit a y
  have mn : m ≤ n := Int.floor_mono (by linarith : x-a ≤ y-a)
  rcases mn.eq_or_lt with e|e
  · rw [← e] at hy'
    exact cell m x y (by linarith) hxy (by linarith)
  have mn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt e
  have left := cell m x (a+m+1) (by linarith) (by linarith) le_rfl
  have right := cell n (a+n) y le_rfl (by linarith) (by linarith)
  have mid : Slope L (a+n - (a+m+1)) (periodic a f (a+n)-periodic a f (a+m+1)) := by
    rw [periodic_shift, Lift.int_shift (periodic_shift a f) a m,
      Lift.int_shift (periodic_shift a f) a n]
    rw [show periodic a f a + (n : ℝ) - (periodic a f a + (m : ℝ) + 1) =
      a+n - (a+m+1) by ring]
    exact Slope.refl hL (by linarith)
  exact (left.join mid).join right

def extend (a : ℝ) (f : ℝ → ℝ) {L : ℝ} (hL : 1 ≤ L)
    (h : OnSeg L a (a+1) f) (hp : f (a+1) = f a + 1) : Lift :=
  Lift.ofBi (periodic a f) (periodic_bi hL h hp) (periodic_shift a f)

variable {hL : 1 ≤ L} {hM : 1 ≤ M} {h : OnSeg L a (a+1) f} {hp : f (a+1) = f a + 1}
    {k : OnSeg M a (a+1) g} {kp : g (a+1) = g a + 1}

theorem extend_bi : Bi L (extend a f hL h hp) := periodic_bi hL h hp

theorem extend_eq {x : ℝ} (hx : a ≤ x) (hy : x ≤ a+1) : extend a f hL h hp x = f x :=
  periodic_eq hp hx hy

theorem extend_near {D : ℝ} (hn : ∀ t, a ≤ t → t ≤ a+1 → |f t - g t| ≤ D)
    (x : ℝ) : |extend a f hL h hp x - extend a g hM k kp x| ≤ D := by
  change |periodic a f x - periodic a g x| ≤ _
  unfold periodic
  rw [add_sub_add_right_eq_sub]
  exact hn _ (reduce_unit a x).1 (reduce_unit a x).2

theorem restrict_near (f g : Lift) (a : ℝ) {D : ℝ}
    (hn : ∀ t, a ≤ t → t ≤ a+1 → |f t - g t| ≤ D)
    (x : ℝ) : |f x - g x| ≤ D := by
  have h := hn _ (reduce_unit a x).1 (reduce_unit a x).2
  rw [Lift.sub_int,Lift.sub_int,sub_sub_sub_cancel_right] at h
  exact h

theorem Lift.eqOn_segment {f g : Lift} (a : ℝ)
    (hn : ∀ t, a ≤ t → t ≤ a+1 → f t = g t) : f = g := by
  ext x
  have h := hn _ (reduce_unit a x).1 (reduce_unit a x).2
  rw [Lift.sub_int,Lift.sub_int] at h
  linarith

end OrderT
