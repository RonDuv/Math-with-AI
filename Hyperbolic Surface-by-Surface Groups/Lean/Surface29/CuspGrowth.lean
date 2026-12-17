import Surface29.CuspAmbient

/-!
# The quantitative lower bound on ambient length

For the discriminant 23 stabilizer the squared Frobenius norm is bounded
exponentially in arbitrary ambient word length. The word need not follow
the stabilizer or even the figure-eight subgroup.
-/
set_option autoImplicit false
namespace Surface29.Nielsen
open Certificate

def plane : Form := ⟨1,0,0,-23⟩
theorem plane_valid : plane.Valid := by unfold Form.Valid; decide +kernel

theorem plane_eval (w : Col) : plane.eval w = w.p.norm - 23 * w.q.norm := by
  have h := plane_valid.complete w
  have e : plane.r = 0 := rfl
  have a1 : plane.a = 1 := rfl
  rw [a1, e, Eis.const_one, one_mul, zero_mul, add_zero, one_mul] at h
  omega

theorem plane_eval_base : plane.eval base = -22 := by decide +kernel

theorem norm_est {x y z : Eis} (h : z = x - y) :
    y.norm ≤ 2 * (x.norm + z.norm) := by
  have e := Eis.add_bound x (-z)
  rw [Eis.norm_neg, h, neg_sub, add_sub_cancel] at e
  simpa only [h] using e

theorem plane_norm (g : Mat) (hd : g.det = 1) (hp : plane.raw g = plane) :
    g.frobenius = 2 + 576 * g.c.norm ∧ g.d.norm = 1 + 23 * g.c.norm := by
  have hiv : plane.raw g.adj = plane := by
    calc
      _ = (plane.raw g).raw g.adj := by rw [hp]
      _ = _ := by rw [← Form.raw_mul, Mat.mul_adj hd]; rfl
  have e₁ := congrArg Form.a hp
  have e₂ := congrArg Form.a hiv
  have e₃ : plane.eval (g.act ⟨0,1⟩) = plane.eval ⟨0,1⟩ := by
    rw [← Form.raw_eval, hp]
  rw [Form.raw_lead,plane_eval] at e₁ e₂
  change g.a.norm - 23 * g.c.norm = 1 at e₁
  change g.d.norm - 23 * (-g.c).norm = 1 at e₂
  rw [Eis.norm_neg] at e₂
  simp [Mat.act, plane_eval] at e₃
  unfold Mat.frobenius
  constructor <;> omega

theorem plane_growth (g : Mat) (hd : g.det = 1) (hp : plane.raw g = plane) {j : ℤ}
    (hj : 1 ≤ j) (h : Near plane j base (g.act base)) :
    g.frobenius ≤ 4096 * j := by
  let v := g.act base
  have hv : plane.eval v = -22 := by
    unfold v
    rw [← Form.raw_eval, hp, plane_eval_base]
  obtain ⟨hf,hn⟩ := plane_norm g hd hp
  change (base.wedge v).norm ≤ j * |plane.eval base| * |plane.eval v| at h
  rw [hv,plane_eval_base] at h
  norm_num at h
  rw [plane_eval] at hv
  have e : base.wedge v = nu * v.q - v.p := by simp [base, nu, Col.wedge]
  have he := norm_est e
  have e' : v.q = g.c * nu + g.d := by simp [v, base, Mat.act, nu]
  have he' := Eis.add_bound v.q (-(g.c * nu))
  have ea : v.q + -(g.c * nu) = g.d := by rw [e']; ring
  have n : nu.norm = 1 := by decide +kernel
  rw [ea, Eis.norm_neg, Eis.norm_mul, n,mul_one] at he'
  rw [Eis.norm_mul, n, one_mul] at he
  linarith only [he, he', hv, hf, hn, h, hj]

def stable : Matˣ := un T (by decide +kernel)

theorem stable_pow (m : ℤ) :
    (↑(stable ^ m) : Mat).det = 1 ∧ (↑(stable ^ m) : Mat).act base = base ∧
    (phi ^ m) c = c := by
  induction m using Int.induction_on with
  | zero => simp [MulAut.one_apply]
  | succ i ih =>
    rw [zpow_add, zpow_one, zpow_add, zpow_one, Units.val_mul, Mat.det_mul, Mat.mul_act,
      MulAut.mul_apply]
    have e : phi c = c := by simp [phi, MulAut.mul_apply]
    have f : (↑stable : Mat).det = 1 := by decide +kernel
    have a : (↑stable : Mat).act base = base := by decide +kernel
    rw [e,f,a,mul_one]
    exact ih
  | pred i ih =>
    rw [zpow_sub, zpow_one, zpow_sub, zpow_one, Units.val_mul, Mat.det_mul, Mat.mul_act,
      MulAut.mul_apply]
    have e : phi⁻¹ c = c := by simp only [phi, mul_inv_rev, MulAut.mul_apply, Ri_c, Si_c]
    have f : (↑stable⁻¹ : Mat).det = 1 := by decide +kernel
    have a : (↑stable⁻¹ : Mat).act base = base := by decide +kernel
    rw [e,f,a,mul_one]
    exact ih

def holonomy (k : K) (m : ℤ) : Mat := rho k * ↑(stable ^ m)
def action (k : K) (m : ℤ) : Aut := MulAut.conj k * phi ^ m

/-- Quantitative undistortion estimate in coordinates for all elements
preserving the oriented plane, with no restriction on the stable exponent. -/
theorem stabilizer_growth (k : K) (m : ℤ) (n : ℕ)
    (hp : plane.raw (holonomy k m) = plane)
    (hw : Within ambient 1 (action k m) n) :
    (holonomy k m).frobenius ≤ 4096 * factor ^ n := by
  obtain ⟨hd,ha,hc⟩ := stable_pow m
  have he : action k m c = k*c*k⁻¹ := by
    rw [action, MulAut.mul_apply, hc, MulAut.conj_apply]
  apply plane_growth _ _ hp (one_le_pow₀ factor_ge)
  · rw [holonomy, Mat.mul_act, ha]
    exact ambient_projection hw he plane plane_valid
  · rw [holonomy, Mat.det_mul, hd, rho_det, one_mul]

end Surface29.Nielsen
