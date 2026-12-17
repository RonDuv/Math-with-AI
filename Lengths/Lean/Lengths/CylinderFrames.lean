import Lengths.Cylinder
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Real
namespace Lengths.Hyp

def revMap (p : A) : A := (p.1, vec (-p.2 0) (p.2 1) (p.2 2))

def rev : Frame := Frame.mkMap revMap
  (by
    intro x y
    refine Prod.ext rfl (vec_ext ?_ rfl rfl)
    simp [revMap, add_comm])
  (by
    intro r x
    refine Prod.ext rfl (vec_ext ?_ rfl rfl)
    simp [revMap])
  (by
    intro x y
    simp only [lor, revMap, dot3, vec0, vec1, vec2, neg_mul_neg])
  (time_pos _)

def swapMap (p : A) : A := (p.1, vec (-p.2 0) (p.2 2) (p.2 1))

def swap : Frame := Frame.mkMap swapMap
  (by
    intro x y
    refine Prod.ext rfl (vec_ext ?_ rfl rfl)
    simp [swapMap, add_comm])
  (by
    intro r x
    refine Prod.ext rfl (vec_ext ?_ rfl rfl)
    simp [swapMap])
  (by
    intro x y
    simp only [lor, swapMap, dot3, vec0, vec1, vec2, neg_mul_neg]
    ring)
  (time_pos _)

def shiftMap (d : ℝ) (p : A) : A :=
  (cosh d * p.1 + sinh d * p.2 0,
   vec (sinh d * p.1 + cosh d * p.2 0) (p.2 1) (p.2 2))

def shift (d : ℝ) : Frame := Frame.mkMap (shiftMap d)
  (by
    intro x y
    refine Prod.ext ?_ (vec_ext ?_ rfl rfl) <;> simp [shiftMap] <;> ring)
  (by
    intro r x
    refine Prod.ext ?_ (vec_ext ?_ rfl rfl) <;> simp [shiftMap] <;> ring)
  (by
    intro x y
    simp only [lor, shiftMap, dot3, vec0, vec1, vec2]
    linear_combination (x.2 0 * y.2 0 - x.1 * y.1) * Real.cosh_sq_sub_sinh_sq d)
  (by simpa [shiftMap] using cosh_pos d)

theorem rev_L (p : A) : rev.L p = revMap p := rfl
theorem swap_L (p : A) : swap.L p = swapMap p := rfl
theorem shift_L (d : ℝ) (p : A) : (shift d).L p = shiftMap d p := rfl

theorem rev_cyl (t x y : ℝ) : rev.act (cyl t x y) = cyl (-t) x y := by
  simp [Frame.act, rev_L, revMap, cyl]

theorem swap_cyl (t x y : ℝ) : swap.act (cyl t x y) = cyl (-t) y x := by
  simp [Frame.act, swap_L, swapMap, cyl, rad_swap y x]

theorem shift_cyl (d t x y : ℝ) : (shift d).act (cyl t x y) = cyl (d + t) x y := by
  refine vec_ext ?_ rfl rfl
  simp only [Frame.act, shift_L, shiftMap, pt_fst, pt_snd, cyl_0, vec0, time_cyl, Real.sinh_add]
  ring

def face (D : ℝ) := (shift D).comp (swap.comp (shift (-D)))

theorem face_cyl (D t x y : ℝ) : (face D).act (cyl t x y) = cyl (2*D-t) y x := by
  rw [face, Frame.comp_act, Frame.comp_act, Function.comp_apply, Function.comp_apply,
    shift_cyl, swap_cyl, shift_cyl]
  congr 1
  ring

theorem face_tau (D : ℝ) (p : V) : tau ((face D).act p) = 2 * D - tau p := by
  conv_lhs => rw [← cyl_tau p, face_cyl, tau_cyl]

theorem face_inv (D : ℝ) : Function.Involutive (face D).act := by
  intro p
  conv_lhs => rw [← cyl_tau p, face_cyl, face_cyl, sub_sub_cancel, cyl_tau]

end Lengths.Hyp
