import OutF3.Cube.Certificates
import OutF3.Cube.Equivariance
import OutF3.Cube.Local
import OutF3.Nielsen.Presentation
import OutF3.Nielsen.Inner

/-!
Pass from the checked equations to the actual automorphism group.
Signed permutations transport the orbit representatives to every valid tuple.
-/

set_option autoImplicit false
namespace OutF3.Cube
open Nielsen Signed

theorem laws : Laws X Y Z := ⟨XX, YY, ZZ, XYX, YZYZ, XZ⟩

def symmetries : S →* Target := laws.extend

@[simp] theorem sym_x : symmetries sx = X := laws.extend_x
@[simp] theorem sym_y : symmetries sy = Y := laws.extend_y
@[simp] theorem sym_z : symmetries sz = Z := laws.extend_z

theorem sx_fact : sx = sy * sz * sy * rot a b := by
  apply eq_of_images <;> decide +kernel

theorem sym_u : symmetries (rot a b) = U := by
  have h := congrArg symmetries sx_fact
  rw [sym_x, map_mul, map_mul, map_mul, sym_y, sym_z] at h
  exact mul_left_cancel h.symm

theorem transportY : Transport Y sy := transportZ.mul transportV

theorem transportX : Transport X sx := by
  rw [sx_fact]
  exact ((transportY.mul transportZ).mul transportY).mul transportU

theorem transport_all (p : S) : Transport (symmetries p) p := by
  induction p using Signed.induction_on with
  | h1 =>
    intro x y _
    rw [map_one, act_one, act_one, mul_one, one_mul]
  | hX p ih => rw [map_mul, sym_x]; exact transportX.mul ih
  | hY p ih => rw [map_mul, sym_y]; exact transportY.mul ih
  | hZ p ih => rw [map_mul, sym_z]; exact transportZ.mul ih

def conj (p : S) : MulAut Target := MulAut.conj (symmetries p)

private theorem e_trivial {x y : Letter} (h : x.1 = y.1) : e x y = 1 := by
  have hv : ∀ x y : Letter, x.1 = y.1 → move x y = [] := by decide +kernel
  rw [e, hv x y h, read]

theorem conj_e (p : S) (x y : Letter) : conj p (e x y) = e (p.1 x) (p.1 y) := by
  by_cases h : x.1 = y.1
  · rw [e_trivial h, map_one, e_trivial ((act_fst_iff p _ _).mpr h)]
  exact mul_inv_eq_iff_eq_mul.mpr (transport_all p x y h)

theorem rot_equiv (p : S) : rot (p.1 a) (p.1 b) * p = p * rot a b := by
  have hab : a.1 ≠ b.1 := by decide
  have hp := (act_fst_iff p _ _).not.mpr hab
  have hca : c.1 ≠ a.1 := by decide
  have hcb : c.1 ≠ b.1 := by decide
  apply eq_of_images
  · rw [act_mul, act_mul, rot_x hp, rot_x hab, act_bar]
  · rw [act_mul, act_mul, rot_y hp, rot_y hab]
  · rw [act_mul, act_mul, rot_other ((act_fst_iff p _ _).not.mpr hca)
      ((act_fst_iff p _ _).not.mpr hcb), rot_other hca hcb]

theorem conj_u (p : S) : conj p U = symmetries (rot (p.1 a) (p.1 b)) := by
  rw [← sym_u, conj, MulAut.conj_apply, ← map_mul, ← rot_equiv, map_mul, mul_inv_cancel_right]

theorem local_rotate : e a b * e (bar b) a = e b a * U := by
  change e a b * e (bar b) a = e b a * ((e b a)⁻¹ * e a b * e (bar b) a)
  group

theorem realize₂ {x y : Letter} (hxy : x.1 ≠ y.1) :
    ∃ p : S, p.1 a = x ∧ p.1 b = y := by
  have h : ∀ x y : Letter, x.1 ≠ y.1 → ∃ z : Letter, x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
    decide +kernel
  obtain ⟨z, hxz, hyz⟩ := h x y hxy
  obtain ⟨p,h₁,h₂,_⟩ := realize hxy hxz hyz
  exact ⟨p,h₁,h₂⟩

private theorem transport_commute (p : S) {u v : Target} (h : Commute u v) :
    Commute (conj p u) (conj p v) := by
  change conj p u * conj p v = conj p v * conj p u
  rw [← map_mul, ← map_mul, h.eq]

theorem independent (x y z t : Letter) (hxz : x.1 ≠ z.1) (hxt : x.1 ≠ t.1)
    (hzy : z.1 ≠ y.1) (hxy : x.1 ≠ y.1) (hzt : z.1 ≠ t.1) :
    Commute (e x y) (e z t) := by
  obtain ⟨p,hx,hy,hz⟩ := realize hxy hxz (Ne.symm hzy)
  have he := transport_commute p local_independent
  simp only [conj_e, hx, hy, hz] at he
  rcases eq_or_eq_bar (x := t) (y := y) (by omega) with rfl | ht
  · exact he
  · rw [ht, e_bar]
    exact he.inv_right

theorem opposite (x y z : Letter) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) :
    Commute (e x y) (e (bar x) z) := by
  by_cases hzy : z.1 = y.1
  · obtain ⟨p,hx,hy⟩ := realize₂ hxy
    have he := transport_commute p local_opposite_same
    simp only [conj_e, act_bar, hx, hy] at he
    rcases eq_or_eq_bar hzy with rfl | hz
    · exact he
    · rw [hz, e_bar]
      exact he.inv_right
  obtain ⟨p,hx,hy,hz⟩ := realize hxy hxz (Ne.symm hzy)
  simpa only [conj_e, act_bar, hx, hy, hz] using transport_commute p local_opposite

theorem all_relations : Relations symmetries e where
  inv x y _ := e_bar x y
  equiv := transport_all
  independent := independent
  opposite := opposite
  chain x y z hxy hxz hyz := by
    obtain ⟨p,hx,hy,hz⟩ := realize hxy hxz hyz
    simpa only [map_mul, conj_e, hx, hy, hz] using congrArg (conj p) local_chain
  chainBar x y z hxy hxz hyz := by
    obtain ⟨p,hx,hy,hz⟩ := realize hxy hxz hyz
    simpa only [map_mul, conj_e, act_bar, hx, hy, hz] using congrArg (conj p) local_chainBar
  rotate x y hxy := by
    obtain ⟨p,hx,hy⟩ := realize₂ hxy
    simpa only [map_mul, conj_e, conj_u, act_bar, hx, hy] using congrArg (conj p) local_rotate

/-- The cube homomorphism defined on the automorphism group itself. -/
noncomputable def hom : MulAut W →* Target := all_relations.extend

theorem hom_E (x y : Letter) (h : x.1 ≠ y.1) : hom (E x y) = read (move x y) :=
  all_relations.extend_E x y h

theorem hom_flip : hom (signed (flipAt 2)) = D :=
  (all_relations.extend_signed sz).trans sym_z

theorem hom_inner (g : W) : hom (MulAut.conj g) = 1 := by
  apply kill_inner hom _ g
  rw [hom_E _ _ (by decide), hom_E _ _ (by decide), hom_E _ _ (by decide),
    hom_E _ _ (by decide)]
  exact local_inner

end OutF3.Cube
