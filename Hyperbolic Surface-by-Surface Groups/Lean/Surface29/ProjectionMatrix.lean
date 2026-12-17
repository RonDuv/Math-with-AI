import Surface29.ProjectionAlgebra

/-!
# Eisenstein columns and matrices

The determinant and scalar product identities in this file are exact in ℤ[u].
A word lists its factors from left to right.
-/
set_option autoImplicit false
namespace Surface29.Certificate

structure Col where
  p : Eis
  q : Eis
deriving Repr, DecidableEq

namespace Col

@[ext] theorem ext {r s : Col} (hp : r.p = s.p) (hq : r.q = s.q) : r = s := by
  cases r
  cases s
  congr

instance : Zero Col := ⟨⟨0,0⟩⟩

def norm (v : Col) := v.p.norm + v.q.norm
def wedge (v w : Col) := v.p * w.q - v.q * w.p
def inner (v w : Col) := v.p.bar * w.p + v.q.bar * w.q

theorem norm_nonneg (v : Col) : 0 ≤ v.norm :=
  add_nonneg v.p.norm_nonneg v.q.norm_nonneg

theorem norm_eq_zero (v : Col) : v.norm = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold norm at h
    have hp := v.p.norm_nonneg
    have hq := v.q.norm_nonneg
    exact ext ((Eis.norm_eq_zero _).mp (by omega)) ((Eis.norm_eq_zero _).mp (by omega))
  · rintro rfl
    rfl

theorem lagrange (v w : Col) :
    (v.wedge w).norm + (v.inner w).norm = v.norm * w.norm := by
  apply Eis.const_injective
  simp only [wedge, inner, norm, Eis.const_add, Eis.const_mul, Eis.const_norm,
    Eis.bar_mul, Eis.bar_add, Eis.bar_sub, Eis.bar_bar]
  ring

theorem hadamard (v w : Col) : (v.wedge w).norm ≤ v.norm * w.norm :=
  (le_add_of_nonneg_right (v.inner w).norm_nonneg).trans_eq (lagrange v w)

theorem cauchy (v w : Col) : (v.inner w).norm ≤ v.norm * w.norm :=
  (le_add_of_nonneg_left (v.wedge w).norm_nonneg).trans_eq (lagrange v w)

end Col

namespace Mat

@[ext] theorem ext {g h : Mat}
    (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) : g = h := by
  cases g
  cases h
  congr

instance : One Mat := ⟨⟨1,0,0,1⟩⟩

theorem one_def : (1 : Mat) = ⟨1,0,0,1⟩ := rfl
theorem mul_def (g h : Mat) : g * h = Mat.mul g h := rfl

instance : Monoid Mat where
  one_mul g := by apply ext <;> simp [one_def, mul_def, mul]
  mul_one g := by apply ext <;> simp [one_def, mul_def, mul]
  mul_assoc g h k := by
    apply ext <;> simp only [mul_def, mul] <;> ring

def act (g : Mat) (v : Col) : Col :=
  ⟨g.a * v.p + g.b * v.q, g.c * v.p + g.d * v.q⟩

def frobenius (g : Mat) : ℤ :=
  g.a.norm + g.b.norm + (g.c.norm + g.d.norm)

@[simp] theorem act_one (v : Col) : (1 : Mat).act v = v := by
  simp [act, one_def]

@[simp] theorem act_zero (g : Mat) : g.act 0 = 0 := by
  change g.act ⟨0,0⟩ = ⟨0,0⟩
  simp [act]

theorem mul_act (g h : Mat) (v : Col) : (g * h).act v = g.act (h.act v) := by
  apply Col.ext <;> simp only [act, mul_def, mul] <;> ring

@[simp] theorem det_one : (1 : Mat).det = 1 := by simp [one_def, det]

theorem det_mul (g h : Mat) : (g * h).det = g.det * h.det := by
  simp only [det, mul_def, mul]
  ring

@[simp] theorem det_adj (g : Mat) : g.adj.det = g.det := by
  simp only [adj, det]
  ring

@[simp] theorem adj_adj (g : Mat) : g.adj.adj = g := by simp [adj]

theorem adj_mul {g : Mat} (h : g.det = 1) : g.adj * g = 1 := by
  have e : g.adj * g = ⟨g.det,0,0,g.det⟩ := by
    apply ext <;> simp only [det, adj, mul_def, mul] <;> ring
  rw [e,h,one_def]

theorem mul_adj {g : Mat} (h : g.det = 1) : g * g.adj = 1 := by
  have e := adj_mul (g := g.adj) (g.det_adj.trans h)
  rwa [adj_adj] at e

theorem adj_act_cancel {g : Mat} (hg : g.det = 1) (v : Col) :
    g.adj.act (g.act v) = v := by rw [← mul_act, adj_mul hg, act_one]

theorem act_adj_cancel {g : Mat} (hg : g.det = 1) (v : Col) :
    g.act (g.adj.act v) = v := by rw [← mul_act, mul_adj hg, act_one]

theorem adj_product (g h : Mat) : (g * h).adj = h.adj * g.adj := by
  apply ext <;> simp only [adj, mul_def, mul] <;> ring

theorem star_mul (g h : Mat) : (g * h).star = h.star * g.star := by
  apply ext <;> simp only [star, mul_def, mul, Eis.bar_add, Eis.bar_mul] <;> ring

@[simp] theorem star_star (g : Mat) : g.star.star = g := by simp [star]

@[simp] theorem det_star (g : Mat) : g.star.det = g.det.bar := by
  simp only [det, star, Eis.bar_neg, Eis.bar_add, Eis.bar_mul]
  ring

theorem bar_mul (g h : Mat) : (g * h).bar = g.bar * h.bar := by
  simp [bar, mul_def, mul]

theorem wedge_act (g : Mat) (v w : Col) :
    (g.act v).wedge (g.act w) = g.det * v.wedge w := by
  simp only [Col.wedge, act, det]
  ring

theorem inner_star (g : Mat) (v w : Col) :
    v.inner (g.star.act w) = (g.act v).inner w := by
  simp only [Col.inner, act, star, Eis.bar_add, Eis.bar_mul]
  ring

theorem norm_act_le (g : Mat) (v : Col) :
    (g.act v).norm ≤ g.frobenius * v.norm := by
  have h₁ := Col.cauchy ⟨g.a.bar,g.b.bar⟩ v
  have h₂ := Col.cauchy ⟨g.c.bar,g.d.bar⟩ v
  simpa only [act, Col.inner, Col.norm, Eis.bar_bar, Eis.norm_bar, frobenius, add_mul]
    using add_le_add h₁ h₂

end Mat

def cusp : Col := ⟨⟨0,2⟩,1⟩

def word (w : List Bool) : Mat := (w.map letter).prod

@[simp] theorem word_nil : word [] = 1 := rfl
@[simp] theorem word_cons (i : Bool) (w : List Bool) :
    word (i :: w) = letter i * word w := rfl
theorem word_append (w u : List Bool) : word (w ++ u) = word w * word u := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih, mul_assoc]

@[simp] theorem det_letter (i : Bool) : (letter i).det = 1 := by
  cases i <;> decide +kernel

@[simp] theorem det_word (w : List Bool) : (word w).det = 1 := by
  induction w with
  | nil => simp
  | cons i w ih => simp [Mat.det_mul, ih]

@[simp] theorem cusp_norm : cusp.norm = 5 := by decide +kernel

theorem letter_bound (i : Bool) : (letter i).frobenius ≤ 7 ∧ (letter i).adj.frobenius ≤ 7 := by
  cases i <;> decide +kernel

theorem norm_act_letter (i : Bool) (v : Col) :
    ((letter i).act v).norm ≤ 7 * v.norm :=
  ((letter i).norm_act_le v).trans
    (mul_le_mul_of_nonneg_right (letter_bound i).1 v.norm_nonneg)

theorem norm_adj_letter (i : Bool) (v : Col) :
    ((letter i).adj.act v).norm ≤ 7 * v.norm :=
  ((letter i).adj.norm_act_le v).trans
    (mul_le_mul_of_nonneg_right (letter_bound i).2 v.norm_nonneg)

end Surface29.Certificate
