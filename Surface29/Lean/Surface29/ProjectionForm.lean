import Surface29.ProjectionMatrix
import Surface29.CertificateStep

/-!
# Integral Hermitian forms

`Form.raw` is the unnormalized Hermitian pullback, and `pull` is the sign-normalized
pullback of the finite graph. A valid form automatically has nonzero leading
coefficient. Both pullbacks preserve the discriminant under unimodular matrices.
-/
set_option autoImplicit false
namespace Surface29.Certificate

theorem Col.bar_inner (v w : Col) : (v.inner w).bar = w.inner v := by
  simp only [Col.inner, Eis.bar_mul, Eis.bar_add, Eis.bar_bar]
  ring

namespace Mat

def neg (g : Mat) : Mat := ⟨-g.a,-g.b,-g.c,-g.d⟩

theorem neg_mul (g h : Mat) : g.neg * h = (g * h).neg := by
  apply ext <;> simp only [neg, mul_def, mul] <;> ring

theorem mul_neg (g h : Mat) : g * h.neg = (g * h).neg := by
  apply ext <;> simp only [neg, mul_def, mul] <;> ring

end Mat

namespace Form

@[ext] theorem ext {s t : Form}
    (ha : s.a = t.a) (hx : s.x = t.x) (hy : s.y = t.y) (hd : s.d = t.d) : s = t := by
  cases s
  cases t
  congr

def r (s : Form) : Eis := ⟨s.x,s.y⟩

def Valid (s : Form) : Prop := s.a * s.d = N s.x s.y - 23

def eval (s : Form) (v : Col) : ℤ := (v.inner (s.mat.act v)).x

def raw (s : Form) (g : Mat) : Form :=
  let m := g.star * (s.mat * g)
  ⟨m.a.x,m.b.x,m.b.y,m.d.x⟩

theorem mat_injective : Function.Injective mat := by
  intro s t h
  exact ext (congrArg (fun m => m.a.x) h) (congrArg (fun m => m.b.x) h)
    (congrArg (fun m => m.b.y) h) (congrArg (fun m => m.d.x) h)

theorem mat_def (s : Form) :
    s.mat = ⟨Eis.const s.a,s.r,s.r.bar,Eis.const s.d⟩ := rfl

@[simp] theorem mat_star (s : Form) : s.mat.star = s.mat := by
  simp [mat_def, Mat.star]

theorem det_mat (s : Form) : s.mat.det = Eis.const (s.a * s.d - N s.x s.y) := by
  change s.mat.det = Eis.const (s.a * s.d - s.r.norm)
  rw [Eis.const_sub, Eis.const_mul, Eis.const_norm]
  rfl

theorem valid_iff_det (s : Form) : s.Valid ↔ s.mat.det = Eis.const (-23) := by
  rw [det_mat, Eis.const_injective.eq_iff]
  unfold Valid
  omega

theorem Valid.ne_zero {s : Form} (hs : s.Valid) : s.a ≠ 0 := by
  intro h
  have hv : s.a * s.d = s.r.norm - 23 := hs
  have hh := s.r.norm_ne_23
  rw [h, zero_mul] at hv
  omega

theorem const_eval (s : Form) (v : Col) :
    Eis.const (s.eval v) = v.inner (s.mat.act v) := by
  apply Eis.const_of_bar
  rw [Col.bar_inner, ← Mat.inner_star, mat_star]

theorem raw_mat (s : Form) (g : Mat) : (s.raw g).mat = g.star * (s.mat * g) := by
  let h := g.star * (s.mat * g)
  have hh : h.star = h := by
    unfold h
    rw [Mat.star_mul, Mat.star_mul, Mat.star_star, mat_star, mul_assoc]
  apply Mat.ext
  · exact Eis.const_of_bar (congrArg Mat.a hh)
  · rfl
  · have hc := congrArg Mat.c hh
    exact hc
  · exact Eis.const_of_bar (congrArg Mat.d hh)

theorem raw_mul (s : Form) (g h : Mat) : s.raw (g * h) = (s.raw g).raw h := by
  apply mat_injective
  simp only [raw_mat, Mat.star_mul, mul_assoc]

theorem raw_eval (s : Form) (g : Mat) (v : Col) :
    (s.raw g).eval v = s.eval (g.act v) := by
  unfold eval
  rw [raw_mat, Mat.mul_act, Mat.mul_act, Mat.inner_star]

theorem raw_lead (s : Form) (g : Mat) : (s.raw g).a = s.eval ⟨g.a,g.c⟩ := rfl

theorem Valid.raw {s : Form} (hs : s.Valid) {g : Mat} (hg : g.det.norm = 1) :
    (s.raw g).Valid := by
  rw [valid_iff_det, raw_mat, Mat.det_mul, Mat.det_mul, Mat.det_star,
    (valid_iff_det s).mp hs]
  calc
    _ = (g.det * g.det.bar) * Eis.const (-23) := by ring
    _ = _ := by rw [← Eis.const_norm, hg, Eis.const_one, one_mul]

theorem Valid.raw_det_one {s : Form} (hs : s.Valid) {g : Mat} (hg : g.det = 1) :
    (s.raw g).Valid := hs.raw (by rw [hg, Eis.norm_one])

theorem Valid.cusp_ne_zero {s : Form} (hs : s.Valid) : s.eval cusp ≠ 0 := by
  let v : Mat := ⟨cusp.p,-1,1,0⟩
  have hv : v.det = 1 := by simp [v, Mat.det]
  exact (hs.raw_det_one hv).ne_zero

theorem Valid.cusp_pos {s : Form} (hs : s.Valid) : 1 ≤ |s.eval cusp| := by
  have h := abs_pos.mpr hs.cusp_ne_zero
  exact h

/-- The identity behind the exact disk-to-graph transition. -/
theorem Valid.complete {s : Form} (hs : s.Valid) (v : Col) :
    (Eis.const s.a * v.p + s.r * v.q).norm = s.a * s.eval v + 23 * v.q.norm := by
  have hdet : Eis.const 23 = s.r * s.r.bar - Eis.const s.a * Eis.const s.d := by
    have h : s.a * s.d = s.r.norm - 23 := hs
    rw [← Eis.const_norm, ← Eis.const_mul, ← Eis.const_sub, h]
    congr 1
    ring
  apply Eis.const_injective
  rw [Eis.const_norm, Eis.const_add, Eis.const_mul, Eis.const_mul, const_eval,
    Eis.const_norm, hdet]
  simp only [mat_def, Col.inner, Mat.act, Eis.bar_add, Eis.bar_mul, Eis.bar_const]
  ring

@[simp] theorem flip_flip (s : Form) : s.flip.flip = s := by simp [flip]

theorem flip_mat (s : Form) : s.flip.mat = s.mat.neg := by
  change (⟨Eis.const (-s.a), -s.r, (-s.r).bar, Eis.const (-s.d)⟩ : Mat) =
    ⟨-Eis.const s.a, -s.r, -s.r.bar, -Eis.const s.d⟩
  rw [Eis.bar_neg, Eis.const_neg, Eis.const_neg]

theorem flip_raw (s : Form) (g : Mat) : s.flip.raw g = (s.raw g).flip := by
  apply mat_injective
  rw [raw_mat, flip_mat, flip_mat, raw_mat, Mat.neg_mul, Mat.mul_neg]

theorem flip_eval (s : Form) (v : Col) : s.flip.eval v = -s.eval v := by
  apply Eis.const_injective
  rw [Eis.const_neg, const_eval, const_eval, flip_mat]
  simp only [Col.inner, Mat.neg, Mat.act]
  ring

theorem Valid.flip {s : Form} (hs : s.Valid) : s.flip.Valid := by
  simpa [Form.flip, Valid, N] using hs

theorem Valid.canon {s : Form} (hs : s.Valid) : s.canon.Valid := by
  unfold Form.canon
  split
  · exact hs
  · exact hs.flip

theorem Valid.canon_pos {s : Form} (hs : s.Valid) : 0 < s.canon.a := by
  have h := hs.ne_zero
  unfold Form.canon
  split
  · assumption
  · change 0 < -s.a
    omega

theorem Valid.canon_flip {s : Form} (hs : s.Valid) : s.flip.canon = s.canon := by
  have h := hs.ne_zero
  by_cases he : 0 < s.a
  · have hf : ¬0 < s.flip.a := by change ¬0 < -s.a; omega
    simp [Form.canon, he, hf]
  · have hf : 0 < s.flip.a := by change 0 < -s.a; omega
    simp [Form.canon, he, hf]

theorem abs_canon_eval (s : Form) (v : Col) :
    |s.canon.eval v| = |s.eval v| := by
  unfold canon
  split
  · rfl
  · rw [flip_eval, abs_neg]

theorem pull_eq (s : Form) (g : Mat) : pull s g = (s.raw g).canon := rfl

theorem Valid.pull_canon {s : Form} (hs : s.Valid) {g : Mat} (hg : g.det = 1) :
    pull s.canon g = (s.raw g).canon := by
  rw [pull_eq]
  change ((if 0 < s.a then s else s.flip).raw g).canon = (s.raw g).canon
  split
  · rfl
  · rw [flip_raw, (hs.raw_det_one hg).canon_flip]

end Form
end Surface29.Certificate
