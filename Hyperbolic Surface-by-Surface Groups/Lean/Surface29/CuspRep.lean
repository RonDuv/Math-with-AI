import Surface29.Nielsen
import Surface29.CuspAlgebra

/-!
# The marked representation and its symmetries

The fiber representation is an honest homomorphism to the matrix monoid,
with explicitly invertible values. The braid half twist acts on it by
an orientation-reversing integral isometry.
-/
set_option autoImplicit false
namespace Surface29.Nielsen
open Certificate

def un (g : Mat) (h : g.det = 1) : Matˣ :=
  ⟨g, g.adj, Mat.mul_adj h, Mat.adj_mul h⟩

def gens : Bool → Matˣ
  | false => un A (by decide +kernel)
  | true => un C (by decide +kernel)

def rho : K →* Mat := (Units.coeHom Mat).comp (FreeGroup.lift gens)

@[simp] theorem rho_a : rho a = A := by
  change (↑(FreeGroup.lift gens (FreeGroup.of false)) : Mat) = _
  rw [FreeGroup.lift_apply_of]
  rfl
@[simp] theorem rho_b : rho b = C := by
  change (↑(FreeGroup.lift gens (FreeGroup.of true)) : Mat) = _
  rw [FreeGroup.lift_apply_of]
  rfl
@[simp] theorem rho_ai : rho a⁻¹ = A.adj := by
  change (↑(FreeGroup.lift gens (FreeGroup.of false)⁻¹) : Mat) = _
  rw [map_inv, FreeGroup.lift_apply_of]
  rfl
@[simp] theorem rho_bi : rho b⁻¹ = C.adj := by
  change (↑(FreeGroup.lift gens (FreeGroup.of true)⁻¹) : Mat) = _
  rw [map_inv, FreeGroup.lift_apply_of]
  rfl

@[simp] theorem rho_det (k : K) : (rho k).det = 1 := by
  induction k using FreeGroup.induction_on with
  | one => simp
  | of i =>
    cases i
    · change (rho a).det = _
      rw [rho_a]; decide +kernel
    · change (rho b).det = _
      rw [rho_b]; decide +kernel
  | inv_of i h =>
    have e := congrArg Mat.det (map_mul rho (FreeGroup.of i) (FreeGroup.of i)⁻¹)
    simpa only [mul_inv_cancel, map_one, Mat.det_one, Mat.det_mul, h, one_mul] using e.symm
  | mul x y hx hy => rw [map_mul, Mat.det_mul, hx, hy, mul_one]

theorem rho_inv (k : K) : rho k⁻¹ = (rho k).adj := by
  calc
    _ = (rho k).adj * rho k * rho k⁻¹ := by rw [Mat.adj_mul (rho_det _), one_mul]
    _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

def base : Col := ⟨⟨0,1⟩,1⟩
def X : Mat := ⟨⟨0,-2⟩,⟨2,1⟩,⟨-1,-1⟩,⟨3,-1⟩⟩
def nu : Eis := ⟨0,1⟩

theorem base_valid {s : Form} (hs : s.Valid) : s.eval base ≠ 0 :=
  (hs.raw_det_one (g := ⟨nu, -1, 1, 0⟩) (by decide +kernel)).ne_zero

theorem eval_valid {s : Form} (hs : s.Valid) (k : K) :
    s.eval ((rho k).act base) ≠ 0 := by
  rw [← Form.raw_eval]
  exact base_valid (hs.raw_det_one (rho_det _))

theorem exact_checks :
    X.det.norm = 1 ∧ X.act base.conj = base ∧ T.act base = base ∧
    A.act base = cusp.scale nu ∧ C.act base = M.act cusp.conj ∧
    nu.norm = 1 ∧ T.det.norm = 1 ∧ M.det.norm = 1 ∧
    X * A.bar = C.adj * X ∧ X * C.bar = C * A * C.adj * X := by
  decide +kernel

theorem rho_c : rho c = A * C * A.adj * C.adj := by simp [c]
theorem c_base : (rho c).act base = base.scale (-1) := by rw [rho_c]; decide +kernel

def barHom : Mat →* Mat where
  toFun := Mat.bar
  map_one' := by decide +kernel
  map_mul' := Mat.bar_mul

theorem intertwines {F G : K →* Mat} {Y : Mat}
    (ha : Y * F a = G a * Y) (hb : Y * F b = G b * Y) (k : K) :
    Y * F k = G k * Y := by
  induction k using FreeGroup.induction_on with
  | one => simp
  | of i => cases i <;> assumption
  | inv_of i ih =>
    let q : K := FreeGroup.of i
    change Y * F q⁻¹ = G q⁻¹ * Y
    calc
      _ = (G q⁻¹ * G q) * Y * F q⁻¹ := by
        rw [← map_mul, inv_mul_cancel, map_one, one_mul]
      _ = G q⁻¹ * (Y * F q) * F q⁻¹ := by rw [mul_assoc (G q⁻¹) (G q), ih]
      _ = _ := by rw [mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  | mul x y hx hy => rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

theorem phi_rho (k : K) : T * rho k = rho (phi k) * T := by
  apply intertwines (F := rho) (G := rho.comp phi.toMonoidHom)
  · change T * rho a = rho (phi a) * T
    simp only [rho_a, phi_a, map_mul, rho_b]
    decide +kernel
  · change T * rho b = rho (phi b) * T
    simp only [rho_a, phi_b, map_mul, rho_b]
    decide +kernel

theorem half_rho (k : K) : X * (rho k).bar = rho (half k) * X := by
  apply intertwines (F := barHom.comp rho) (G := rho.comp half.toMonoidHom)
  · change X * (rho a).bar = rho (half a) * X
    rw [rho_a, half_a, rho_bi]
    decide +kernel
  · change X * (rho b).bar = rho (half b) * X
    simp only [rho_a, half_b, map_mul, rho_b, rho_bi]
    decide +kernel

end Surface29.Nielsen
