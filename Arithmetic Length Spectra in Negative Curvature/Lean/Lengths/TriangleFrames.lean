import Lengths.CylinderFrames

/-!
# A centered ideal triangle in the hyperboloid

The time coordinate and three spatial coordinates are denoted T, Z, X, Y.
The three vertex frames are rotations in the Z,X plane. The standard side
joins the ends numbered 0 and 1. Its other translates join i to i+1.
-/
set_option autoImplicit false
noncomputable section
open Real
namespace Lengths.Hyp.Triangle

def q : ℝ := 1 / √3
def a : ℝ := log (2 * q)

theorem q_pos : 0 < q := by unfold q; positivity

theorem q_sq : q ^ 2 = 1 / 3 := by
  rw [q, div_pow, Real.sq_sqrt (by norm_num), one_pow]

theorem exp_a : exp a = 2 * q := exp_log (mul_pos (by norm_num) q_pos)

theorem exp_neg_a : exp (-a) = 3 * q / 2 := by
  rw [exp_neg, exp_a]
  have hq := q_pos.ne'
  field_simp
  linarith [q_sq]

def rotMap (p : A) : A :=
  (p.1, vec (-p.2 0 / 2 - 3 * q * p.2 1 / 2)
    (3 * q * p.2 0 / 2 - p.2 1 / 2) (p.2 2))

def rot : Frame := Frame.mkMap rotMap
  (by
    intro u v
    refine Prod.ext rfl (vec_ext ?_ ?_ rfl) <;> simp [rotMap] <;> ring)
  (by
    intro r u
    refine Prod.ext rfl (vec_ext ?_ ?_ rfl) <;> simp [rotMap] <;> ring)
  (by
    intro u v
    simp only [lor, rotMap, dot3, vec0, vec1, vec2]
    linear_combination 9 / 4 * (u.2 0 * v.2 0 + u.2 1 * v.2 1) * q_sq)
  (time_pos _)

theorem rot_L (p : A) : rot.L p = rotMap p := rfl

theorem rot_sq_L (p : A) :
    rot.L (rot.L p) =
      (p.1, vec (-p.2 0 / 2 + 3 * q * p.2 1 / 2)
        (-3 * q * p.2 0 / 2 - p.2 1 / 2) (p.2 2)) := by
  refine Prod.ext rfl (vec_ext ?_ ?_ rfl)
  · simp only [rot_L, rotMap, vec0, vec1]
    linear_combination -(9 / 4) * p.2 0 * q_sq
  · simp only [rot_L, rotMap, vec0, vec1]
    linear_combination -(9 / 4) * p.2 1 * q_sq

theorem rot_cube_L (p : A) : rot.L (rot.L (rot.L p)) = p := by
  rw [rot_sq_L (rot.L p)]
  refine Prod.ext rfl (vec_ext ?_ ?_ rfl)
  · simp only [rot_L, rotMap, vec0, vec1]
    linear_combination 9 / 4 * p.2 0 * q_sq
  · simp only [rot_L, rotMap, vec0, vec1]
    linear_combination 9 / 4 * p.2 1 * q_sq

theorem rot_symm_L (p : A) : rot.symm.L p = rot.L (rot.L p) := by
  apply rot.L.injective
  change rot.L (rot.L.symm p) = _
  rw [rot.L.apply_symm_apply, rot_cube_L]

theorem rot_cube (x : V) : rot.act (rot.act (rot.act x)) = x := by
  change (rot.L (pt (rot.act (rot.act x)))).2 = x
  rw [rot.pt_act, rot.pt_act, rot_cube_L, pt_snd]

/-- The local end frame mapped into the common ambient coordinates. -/
def E (i : Fin 3) : Frame := ![Frame.refl, rot, rot.comp rot] i

theorem E_zero : E 0 = Frame.refl := rfl
theorem E_one : E 1 = rot := rfl
theorem E_two : E 2 = rot.comp rot := rfl

theorem E_succ (i : Fin 3) (x : V) :
    (E (i + 1)).act x = (E i).act (rot.act x) := by
  fin_cases i
  · rfl
  · exact congrFun (Frame.comp_act rot rot) x
  · change x = (rot.comp rot).act (rot.act x)
    rw [Frame.comp_act, Function.comp_apply, rot_cube]

theorem E_succ_symm (i : Fin 3) (x : V) :
    (E (i + 1)).symm.act ((E i).act x) = rot.symm.act x := by
  apply (E (i + 1)).equiv.injective
  change (E (i + 1)).act _ = (E (i + 1)).act _
  rw [Frame.act_symm_act, E_succ, Frame.act_symm_act]

@[simp] theorem time_E (i : Fin 3) (x : V) : time ((E i).act x) = time x := by
  change (pt ((E i).act x)).1 = (pt x).1
  rw [Frame.pt_act]
  fin_cases i <;> rfl

@[simp] theorem time_E_symm (i : Fin 3) (x : V) :
    time ((E i).symm.act x) = time x := by
  rw [← time_E i ((E i).symm.act x), Frame.act_symm_act]

/-- The standard side in the initial end frame. -/
def sideMap (p : A) : A :=
  (q * (2 * p.1 + p.2 1), vec (q * (p.1 - 3 * p.2 0 + 2 * p.2 1) / 2)
    (p.2 1 + (p.1 + p.2 0) / 2) (p.2 2))

def C : Frame := Frame.mkMap sideMap
  (by
    intro u v
    refine Prod.ext ?_ (vec_ext ?_ ?_ rfl) <;> simp [sideMap] <;> ring)
  (by
    intro r u
    refine Prod.ext ?_ (vec_ext ?_ ?_ rfl) <;> simp [sideMap] <;> ring)
  (by
    intro u v
    simp only [lor, sideMap, dot3, vec0, vec1, vec2]
    linear_combination ((u.1 - 3 * u.2 0 + 2 * u.2 1) *
      (v.1 - 3 * v.2 0 + 2 * v.2 1) / 4 - (2 * u.1 + u.2 1) * (2 * v.1 + v.2 1)) * q_sq)
  (by simp [sideMap, q_pos])

theorem C_L (p : A) : C.L p = sideMap p := rfl

/-- The standard side in the terminal end frame. -/
theorem rot_symm_C_L (p : A) :
    rot.symm.L (C.L p) = (q * (2 * p.1 + p.2 1),
      vec (q * (p.1 + 3 * p.2 0 + 2 * p.2 1) / 2)
        (-p.2 1 - (p.1 - p.2 0) / 2) (p.2 2)) := by
  rw [rot_symm_L, rot_sq_L, C_L]
  refine Prod.ext rfl (vec_ext ?_ ?_ rfl)
  · simp only [sideMap, vec0, vec1]
    ring
  · simp only [sideMap, vec0, vec1]
    linear_combination -(3 / 4) * (p.1 - 3 * p.2 0 + 2 * p.2 1) * q_sq

def side (i : Fin 3) : Frame := (E i).comp C

theorem side_act (i : Fin 3) (x : V) : (side i).act x = (E i).act (C.act x) :=
  congrFun (Frame.comp_act _ _) _

theorem side_in (i : Fin 3) (x : V) : (E i).symm.act ((side i).act x) = C.act x := by
  rw [side_act, Frame.symm_act_act]

theorem side_out (i : Fin 3) (x : V) :
    (E (i + 1)).symm.act ((side i).act x) = rot.symm.act (C.act x) := by
  rw [side_act, E_succ_symm]

def zCoord (i : Fin 3) (x : V) : ℝ := (E i).symm.act x 0

theorem zCoord_zero (x : V) : zCoord 0 x = x 0 := rfl

theorem zCoord_one (x : V) : zCoord 1 x = -x 0 / 2 + 3 * q * x 1 / 2 := by
  rw [zCoord, E_one, Frame.act, rot_symm_L, rot_sq_L]
  rfl

theorem zCoord_two (x : V) : zCoord 2 x = -x 0 / 2 - 3 * q * x 1 / 2 := by
  have h : (E 2).symm.act x = rot.act x := by
    apply (E 2).equiv.injective
    change (E 2).act _ = (E 2).act _
    rw [Frame.act_symm_act, E_two, Frame.comp_act, Function.comp_apply, rot_cube]
  rw [zCoord, h]
  rfl

theorem zCoord_sum (x : V) : zCoord 0 x + zCoord 1 x + zCoord 2 x = 0 := by
  rw [zCoord_zero, zCoord_one, zCoord_two]
  ring

theorem zCoord_lower (i : Fin 3) (x : V) : -time x < zCoord i x := by
  have hp := time_plus_pos ((E i).symm.act x)
  rw [time_E_symm] at hp
  unfold zCoord
  linarith

theorem zCoord_separated (i j : Fin 3) (x : V)
    (hi : time x / 2 < zCoord i x) (hj : time x / 2 < zCoord j x) : i = j := by
  have h₀ := zCoord_lower 0 x
  have h₁ := zCoord_lower 1 x
  have h₂ := zCoord_lower 2 x
  have he := zCoord_sum x
  have hc : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc i with rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl <;>
    first | rfl | exfalso; linarith

end Lengths.Hyp.Triangle
