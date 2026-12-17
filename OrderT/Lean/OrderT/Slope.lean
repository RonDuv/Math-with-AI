import OrderT.Line

/-! Two-sided bounds on differences, with no division needed to add adjacent intervals. -/
set_option autoImplicit false
noncomputable section
namespace OrderT

def Slope (L x y : ℝ) : Prop := y ≤ L*x ∧ x ≤ L*y

namespace Slope
variable {L M x y z x' y' : ℝ}

theorem symm (h : Slope L x y) : Slope L y x := ⟨h.2,h.1⟩

theorem add (a : Slope L x y) (b : Slope L x' y') : Slope L (x+x') (y+y') := by
  unfold Slope
  rw [mul_add, mul_add]
  exact ⟨add_le_add a.1 b.1, add_le_add a.2 b.2⟩

theorem join {u v w : ℝ} (a : Slope L (y-x) (v-u)) (b : Slope L (z-y) (w-v)) :
    Slope L (z-x) (w-u) := by
  simpa only [sub_add_sub_cancel] using b.add a

theorem scale (a : Slope L x y) {t : ℝ} (ht : 0 ≤ t) : Slope L (t*x) (t*y) := by
  constructor
  · rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left a.1 ht
  · rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left a.2 ht

theorem trans (a : Slope L x y) (b : Slope M y z) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    Slope (M*L) x z := by
  constructor
  · rw [mul_assoc]
    exact b.1.trans (mul_le_mul_of_nonneg_left a.1 hm)
  · rw [mul_comm M, mul_assoc]
    exact a.2.trans (mul_le_mul_of_nonneg_left b.2 hl)

theorem refl (h : 1 ≤ L) (hx : 0 ≤ x) : Slope L x x :=
  ⟨le_mul_of_one_le_left hx h, le_mul_of_one_le_left hx h⟩

theorem nonneg (a : Slope L x y) (hl : 0 < L) (hx : 0 ≤ x) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right (hx.trans a.2) hl

theorem pos (a : Slope L x y) (hl : 0 < L) (hx : 0 < x) : 0 < y :=
  pos_of_mul_pos_right (hx.trans_le a.2) hl.le

theorem weaken (a : Slope L x y) (h : L ≤ M) (hl : 0 < L) (hx : 0 ≤ x) : Slope M x y :=
  ⟨a.1.trans (mul_le_mul_of_nonneg_right h hx),
    a.2.trans (mul_le_mul_of_nonneg_right h (a.nonneg hl hx))⟩
end Slope

def OnSeg (L a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, a ≤ x → x ≤ y → y ≤ b → Slope L (y-x) (f y-f x)

theorem OnSeg.join {L a b c : ℝ} {f : ℝ → ℝ} (h : OnSeg L a b f) (k : OnSeg L b c f) :
    OnSeg L a c f := by
  intro x y ax xy yc
  rcases le_total y b with yb|by'
  · exact h ax xy yb
  rcases le_total b x with bx|xb
  · exact k bx xy yc
  exact (h ax xb le_rfl).join (k le_rfl by' yc)

structure Bi (L : ℝ) (f : ℝ → ℝ) : Prop where
  one : 1 ≤ L
  slope : ∀ ⦃x y⦄, x ≤ y → Slope L (y-x) (f y-f x)

namespace Bi
variable {L M : ℝ} {f g : ℝ → ℝ}

theorem pos (h : Bi L f) : 0 < L := lt_of_lt_of_le zero_lt_one h.one
theorem nn (h : Bi L f) : 0 ≤ L := h.pos.le

theorem sm (h : Bi L f) : StrictMono f := by
  intro x y xy
  exact sub_pos.mp ((h.slope xy.le).pos h.pos (sub_pos.mpr xy))

theorem onSeg (h : Bi L f) (a b : ℝ) : OnSeg L a b f := fun _ _ _ hxy _ => h.slope hxy

theorem weaken (h : Bi L f) (e : L ≤ M) : Bi M f :=
  ⟨h.one.trans e, fun _ _ hxy => (h.slope hxy).weaken e h.pos (sub_nonneg.mpr hxy)⟩

theorem abs_sub (h : Bi L f) (x y : ℝ) : |f x - f y| ≤ L * |x-y| := by
  rcases le_total y x with hy|hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.sm.monotone hy)), abs_of_nonneg (sub_nonneg.mpr hy)]
    exact (h.slope hy).1
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (h.sm.monotone hy)),
      abs_of_nonneg (sub_nonneg.mpr hy)]
    exact (h.slope hy).1

theorem cont (h : Bi L f) : Continuous f := by
  have hl : LipschitzWith ⟨L,h.nn⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact h.abs_sub x y
  exact hl.continuous

theorem comp (h : Bi L f) (k : Bi M g) : Bi (L*M) (f ∘ g) :=
  ⟨one_le_mul_of_one_le_of_one_le h.one k.one,
    fun _ _ e => (k.slope e).trans (h.slope (k.sm.monotone e)) k.nn h.nn⟩

theorem mul {F G : Lift} (h : Bi L F) (k : Bi M G) : Bi (L*M) (F*G : Lift) := h.comp k

theorem inv {F : Lift} (h : Bi L F) : Bi L (F⁻¹ : Lift) := by
  refine ⟨h.one, ?_⟩
  intro x y e
  simpa only [Lift.apply_inv] using (h.slope (F⁻¹.mono e)).symm

theorem rot (t : ℝ) : Bi 1 (Lift.rot t) := by
  constructor
  · exact le_rfl
  intro x y e
  simp [Slope]

theorem ident : Bi 1 (1 : Lift) := by
  refine ⟨le_rfl, ?_⟩
  intro x y e
  exact Slope.refl le_rfl (sub_nonneg.mpr e)

end Bi

namespace Lift

theorem int_shift {f : ℝ → ℝ} (h : ∀ x, f (x+1) = f x + 1) (x : ℝ) (m : ℤ) :
    f (x+m) = f x + m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => push_cast at *; rw [← add_assoc, h, ih, add_assoc]
  | pred i ih =>
    push_cast at *
    have k := h (x + (-↑i - 1))
    rw [show x + (-↑i - 1) + 1 = x + -↑i by ring, ih] at k
    linarith

def ofBi (f : ℝ → ℝ) {L : ℝ} (h : Bi L f) (p : ∀ x, f (x+1) = f x + 1) : Lift where
  toFun := f
  strict := h.sm
  onto := by
    intro y
    let m := ⌊y - f 0⌋
    have lo : (m : ℝ) ≤ y - f 0 := Int.floor_le _
    have hi : y - f 0 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hm : f (m : ℝ) = f 0 + m := by simpa using int_shift p 0 m
    have a : y ∈ Set.Icc (f (m : ℝ)) (f (m+1 : ℝ)) := by
      rw [p,hm]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc
      (show (m : ℝ) ≤ m + 1 by linarith) h.cont.continuousOn a
    exact ⟨x,hx⟩
  shift := p

@[simp] theorem ofBi_apply (f : ℝ → ℝ) {L : ℝ} (h : Bi L f)
    (p : ∀ x, f (x+1) = f x + 1) (x : ℝ) : ofBi f h p x = f x := rfl

end Lift
end OrderT
