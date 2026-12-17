import OrderT.Interpolate
import OrderT.Slots

/-! Construct increasing maps on the line from the ordered slots. The coordinate
changes need only have small relative distortion on adjacent slots. -/
set_option autoImplicit false
noncomputable section
namespace OrderT
namespace Slots

variable {A : Type} [LinearOrder A] {e : A} {s : Fin 4 → Equiv.Perm A} (D : Slots e s)

def pt (q : A) (t : ℝ) : ℝ := D.x q + D.l q * t

@[simp] theorem pt_zero (q : A) : D.pt q 0 = D.x q := by simp [pt]
@[simp] theorem pt_one (q : A) : D.pt q 1 = D.x q + D.l q := by simp [pt]

theorem pt_sub (q : A) (v u : ℝ) : D.pt q v - D.pt q u = D.l q * (v-u) := by
  unfold pt
  ring

theorem pt_mono (q : A) : Monotone (D.pt q) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (D.l_nonneg q)) _

theorem pt_unit (q : A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ D.pt q t ∧ D.pt q t ≤ 1 := by
  have h := D.pt_mono q ht
  have k := D.pt_mono q ht'
  rw [pt_zero] at h
  rw [pt_one] at k
  exact ⟨(D.x_nonneg q).trans h,k.trans (D.right_le q)⟩

theorem crosses {q r : A} (h : q < r) {v u : ℝ} (hv : v ≤ 1) (hu : 0 ≤ u) :
    D.pt q v ≤ D.pt r u := by
  apply (D.pt_mono q hv).trans
  apply le_trans _ (D.pt_mono r hu)
  rw [pt_one, pt_zero]
  exact D.ordered h

abbrev Pairs (A : Type) := A × Set.Icc (0 : ℝ) 1

def src (p : Pairs A) := D.pt p.1 p.2.val

theorem src_full : Fills D.src := by
  intro t ht ht' δ hδ
  obtain ⟨q,u,hu,hu',he⟩ := D.dense t ht ht' δ hδ
  exact ⟨(q,⟨u,hu,hu'⟩),he⟩

def target (i : Fin 4) (v : A → Lift) (p : Pairs A) :=
  D.pt (s i p.1) (v p.1 p.2.val)

theorem target_full (i : Fin 4) {v : A → Lift} (h0 : ∀ q, v q 0 = 0) :
    Fills (D.target i v) := by
  intro t ht ht' δ hδ
  obtain ⟨q,u,hu,hu',he⟩ := D.dense t ht ht' δ hδ
  obtain ⟨r,rfl⟩ := (s i).surjective q
  have iz : (v r)⁻¹ 0 = 0 := by rw [← h0 r,Lift.inv_apply,h0 r]
  refine ⟨(r,⟨(v r)⁻¹ u,Lift.on_unit iz hu hu'⟩),?_⟩
  change |D.pt (s i r) (v r ((v r)⁻¹ u)) - t| < δ
  rw [Lift.apply_inv]
  exact he

theorem same (i : Fin 4) {q : A} {v : Lift} (hv : Bi 2 v)
    {t u : ℝ} (h : t ≤ u) : Slope 32 (D.pt q u - D.pt q t)
      (D.pt (s i q) (v u) - D.pt (s i q) (v t)) := by
  rw [pt_sub,pt_sub]
  have l : Slope 16 (D.l q) (D.l (s i q)) := D.ratio i q
  have h1 := (hv.slope h).scale (D.l_nonneg q)
  have h2 := l.scale (sub_nonneg.mpr (v.mono h))
  rw [mul_comm (v u-v t),mul_comm (v u-v t)] at h2
  have h3 := h1.trans h2 (by norm_num) (by norm_num)
  norm_num at h3
  exact h3

theorem different (i : Fin 4) {q r : A} (h : q < r)
    {v : A → Lift} (h0 : ∀ q, v q 0 = 0) (hv : ∀ q, Bi 2 (v q))
    {t u : ℝ} (ht : t ≤ 1) (hu : 0 ≤ u) :
    Slope 32 (D.pt r u - D.pt q t) (D.pt (s i r) (v r u) - D.pt (s i q) (v q t)) := by
  have left := D.same i (q := q) (hv q) ht
  have right := D.same i (q := r) (hv r) hu
  have h1 : v q 1 = 1 := by simpa [h0 q] using (v q).add_one 0
  rw [h1] at left
  rw [h0] at right
  have mid : Slope 32 (D.pt r 0 - D.pt q 1) (D.pt (s i r) 0 - D.pt (s i q) 1) := by
    rw [pt_zero,pt_one,pt_zero,pt_one]
    have h2 : Slope 16 (D.x r - (D.x q + D.l q)) (D.x (s i r) - (D.x (s i q) + D.l (s i q))) :=
      D.gap i h
    exact h2.weaken (by norm_num) (by norm_num) (sub_nonneg.mpr (D.ordered h))
  exact (left.join mid).join right

private theorem turn {a b x y : ℝ} (_h : b ≤ a) (ord : a ≤ b)
    (h' : Slope 32 (a-b) (x-y)) : Slope 32 (b-a) (y-x) := by
  unfold Slope at *
  constructor <;> linarith

theorem bounds (i : Fin 4) (v : A → Lift) (h0 : ∀ q, v q 0 = 0)
    (hv : ∀ q, Bi 2 (v q)) : GraphBounds D.src (D.target i v) := by
  refine ⟨fun p => D.pt_unit _ p.2.property.1 p.2.property.2, ?_,
    D.src_full,D.target_full i h0,?_⟩
  · intro p
    obtain ⟨l,r⟩ := Lift.on_unit (h0 p.1) p.2.property.1 p.2.property.2
    exact D.pt_unit _ l r
  · rintro ⟨q,t,ht,ht'⟩ ⟨r,u,hu,hu'⟩ h
    change D.pt q t ≤ D.pt r u at h
    change Slope 32 (D.pt r u - D.pt q t) (D.pt (s i r) (v r u) - D.pt (s i q) (v q t))
    rcases lt_trichotomy q r with qr|qr|qr
    · exact D.different i qr h0 hv ht' hu
    · subst r
      rcases le_total t u with tu|ut
      · exact D.same i (hv q) tu
      · exact turn (D.pt_mono q ut) h (D.same i (hv q) ut)
    · exact turn (D.crosses qr hu' ht) h (D.different i qr h0 hv hu' ht)

theorem make (i : Fin 4) (v : A → Lift) (h0 : ∀ q, v q 0 = 0) (hv : ∀ q, Bi 2 (v q)) :
    ∃ f : Lift, Bi 32 f ∧ f 0 = 0 ∧
      ∀ q t, 0 ≤ t → t ≤ 1 → f (D.pt q t) = D.pt (s i q) (v q t) := by
  obtain ⟨f,hf,hz,hm⟩ := (D.bounds i v h0 hv).realize
  exact ⟨f,hf,hz,fun q t h h' => hm (q,⟨t,h,h'⟩)⟩

end Slots
end OrderT
