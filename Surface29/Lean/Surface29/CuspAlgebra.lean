import Surface29.ProjectionForm
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Projection estimates over the Eisenstein order

For ideal points represented by two columns, keep the numerator of the
hyperbolic cosine formula and clear all denominators. The resulting inequalities
can be composed without a model of the real hyperbolic plane.
-/
set_option autoImplicit false
namespace Surface29.Certificate

def Col.scale (v : Col) (r : Eis) : Col := ⟨r*v.p, r*v.q⟩
def Col.conj (v : Col) : Col := ⟨v.p.bar,v.q.bar⟩

@[simp] theorem Col.conj_conj (v : Col) : v.conj.conj = v := by simp [conj]
@[simp] theorem Mat.conj_act (g : Mat) (v : Col) :
    (g.act v).conj = g.bar.act v.conj := by simp [Col.conj, act, bar]

theorem Mat.act_scale (g : Mat) (v : Col) (r : Eis) :
    g.act (v.scale r) = (g.act v).scale r := by
  apply Col.ext <;> simp only [act,Col.scale] <;> ring

theorem Mat.adj_after (g : Mat) (v : Col) :
    g.adj.act (g.act v) = v.scale g.det := by
  apply Col.ext <;> simp only [act, adj, det, Col.scale] <;> ring

theorem Col.wedge_reverse (v w : Col) : w.wedge v = -v.wedge w := by
  unfold wedge
  ring

theorem Col.wedge_conj (v w : Col) : v.conj.wedge w.conj = (v.wedge w).bar := by
  simp [wedge,conj]

theorem Col.wedge_scale (v w : Col) (r t : Eis) :
    (v.scale r).wedge (w.scale t) = r*t*v.wedge w := by
  simp only [scale,wedge]
  ring

theorem Eis.add_bound (r t : Eis) :
    (r+t).norm ≤ 2 * (r.norm + t.norm) := by
  have h := Eis.norm_nonneg (r-t)
  have e : (r+t).norm + (r-t).norm = 2 * (r.norm + t.norm) := by
    apply Eis.const_injective
    rw [Eis.const_add, Eis.const_mul, Eis.const_add, Eis.const_norm, Eis.const_norm,
      Eis.const_norm, Eis.const_norm, Eis.bar_add, Eis.bar_sub, Eis.const_eq_cast]
    push_cast
    ring
  omega

namespace Form

def conj (s : Form) : Form := ⟨s.a,s.x+s.y,-s.y,s.d⟩
def pairing (s : Form) (v w : Col) : Eis := v.inner (s.mat.act w)

theorem conj_mat (s : Form) : s.conj.mat = s.mat.bar := by
  apply Mat.ext
  · exact (Eis.bar_const _).symm
  · rfl
  · rfl
  · exact (Eis.bar_const _).symm

theorem Valid.conj {s : Form} (h : s.Valid) : s.conj.Valid := by
  have hn : N (s.x+s.y) (-s.y) = N s.x s.y := by unfold N; ring
  simpa only [Valid,Form.conj,hn] using h

theorem eval_conj (s : Form) (v : Col) : s.conj.eval v = s.eval v.conj := by
  apply Eis.const_injective
  rw [const_eval, const_eval, conj_mat]
  have h : v.inner (s.mat.act v.conj).conj = (v.conj.inner (s.mat.act v.conj)).bar := by
    simp [Col.conj,Col.inner]
  rw [Mat.conj_act, Col.conj_conj] at h
  rw [h, ← const_eval, Eis.bar_const]

theorem eval_scale (s : Form) (v : Col) (r : Eis) :
    s.eval (v.scale r) = r.norm * s.eval v := by
  apply Eis.const_injective
  rw [Eis.const_mul, Eis.const_norm, const_eval, const_eval, Mat.act_scale]
  simp only [Col.scale, Col.inner, Eis.bar_mul]
  ring

theorem pairing_id {s : Form} (hs : s.Valid) (v w : Col) :
    (s.pairing v w).norm = s.eval v * s.eval w + 23 * (v.wedge w).norm := by
  let g : Mat := ⟨v.p,w.p,v.q,w.q⟩
  have he : g.star * (s.mat * g) =
      (⟨Eis.const (s.eval v), s.pairing v w,
          (s.pairing v w).bar, Eis.const (s.eval w)⟩ : Mat) := by
    have h : (s.pairing v w).bar = s.pairing w v := by
      unfold pairing
      rw [Col.bar_inner, ← Mat.inner_star, mat_star]
    rw [const_eval, const_eval, h]
    rfl
  have eq := congrArg Mat.det he
  rw [Mat.det_mul, Mat.det_mul, Mat.det_star, (valid_iff_det s).mp hs] at eq
  have hg : g.det = v.wedge w := by simp only [g, Mat.det, Col.wedge]; ring
  rw [hg] at eq
  change (v.wedge w).bar * (Eis.const (-23) * v.wedge w) =
    Eis.const (s.eval v) * Eis.const (s.eval w) + -(s.pairing v w * (s.pairing v w).bar) at eq
  apply Eis.const_injective
  simp only [Eis.const_add, Eis.const_mul, Eis.const_norm]
  rw [Eis.const_neg] at eq
  calc
    _ = Eis.const (s.eval v) * Eis.const (s.eval w) -
      ((v.wedge w).bar * (-Eis.const 23 * v.wedge w)) := by rw [eq]; ring
    _ = _ := by ring

theorem column_relation (s : Form) (v w z : Col) :
    v.wedge z * Eis.const (s.eval w) =
      v.wedge w * s.pairing w z + w.wedge z * s.pairing w v := by
  rw [const_eval]
  simp only [Col.wedge, pairing, Col.inner, Mat.act]
  ring

end Form

/-- An entirely integral projection bound for two columns. -/
def Near (s : Form) (c : ℤ) (v w : Col) : Prop :=
  (v.wedge w).norm ≤ c * |s.eval v| * |s.eval w|

def Uniform (c : ℤ) (v w : Col) : Prop := ∀ s : Form, s.Valid → Near s c v w

variable {s : Form} {x y z : Col} {j k : ℤ}

theorem Near.symm (h : Near s j x y) : Near s j y x := by
  unfold Near at *
  rw [Col.wedge_reverse x y, Eis.norm_neg, mul_right_comm]
  exact h

theorem Near.inner_estimate (hs : s.Valid) (hj : 1 ≤ j) (h : Near s j x y) :
    (s.pairing x y).norm ≤ 24 * j * |s.eval x| * |s.eval y| := by
  rw [Form.pairing_id hs]
  have hb : s.eval x * s.eval y ≤ |s.eval x| * |s.eval y| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hm := mul_le_mul_of_nonneg_right hj
    (mul_nonneg (abs_nonneg (s.eval x)) (abs_nonneg (s.eval y)))
  unfold Near at h
  linarith only [hb,hm,h]

theorem Near.compose (hs : s.Valid) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hy : s.eval y ≠ 0) (h : Near s j x y) (h' : Near s k y z) :
    Near s (96 * j * k) x z := by
  have h₁ := mul_le_mul h (h'.inner_estimate hs hk) (Eis.norm_nonneg _)
    (le_trans (Eis.norm_nonneg _) h)
  have h₂ := mul_le_mul h' (h.symm.inner_estimate hs hj) (Eis.norm_nonneg _)
    (le_trans (Eis.norm_nonneg _) h')
  have t := Eis.add_bound (x.wedge y * s.pairing y z) (y.wedge z * s.pairing y x)
  rw [← Form.column_relation, Eis.norm_mul, Eis.norm_const, Eis.norm_mul, Eis.norm_mul] at t
  have hp : 0 < |s.eval y|^2 := pow_pos (abs_pos.mpr hy) _
  apply le_of_mul_le_mul_right _ hp
  rw [← sq_abs (s.eval y)] at t
  linarith only [h₁, h₂, t]

theorem Uniform.symm (h : Uniform j x y) : Uniform j y x :=
  fun s hs => (h s hs).symm

theorem Uniform.act (h : Uniform j x y) {g : Mat} (hg : g.det.norm = 1) :
    Uniform j (g.act x) (g.act y) := by
  intro s hs
  have hh := h _ (hs.raw hg)
  unfold Near at *
  rw [Form.raw_eval, Form.raw_eval] at hh
  rwa [Mat.wedge_act, Eis.norm_mul, hg, one_mul]

theorem Uniform.conj (h : Uniform j x y) : Uniform j x.conj y.conj := by
  intro s hs
  have hh := h _ hs.conj
  unfold Near at *
  rw [Form.eval_conj, Form.eval_conj] at hh
  rwa [Col.wedge_conj, Eis.norm_bar]

theorem uniform_scale_iff {r t : Eis} (hr : r.norm = 1) (ht : t.norm = 1) :
    Uniform j (x.scale r) (y.scale t) ↔ Uniform j x y := by
  simp only [Uniform, Near, Col.wedge_scale, Form.eval_scale, Eis.norm_mul, hr, ht, one_mul]

theorem uniform_act_iff {g : Mat} (hg : g.det.norm = 1) :
    Uniform j (g.act x) (g.act y) ↔ Uniform j x y := by
  refine ⟨fun h => ?_, fun h => h.act hg⟩
  have hh := h.act (g := g.adj) (by rwa [Mat.det_adj])
  rwa [Mat.adj_after, Mat.adj_after, uniform_scale_iff hg hg] at hh

theorem uniform_conj_iff : Uniform j x.conj y.conj ↔ Uniform j x y := by
  refine ⟨fun h => ?_, Uniform.conj⟩
  simpa only [Col.conj_conj] using h.conj

end Surface29.Certificate
