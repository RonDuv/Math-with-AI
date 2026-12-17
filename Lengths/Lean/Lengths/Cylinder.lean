import Lengths.Boost
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Cylindrical coordinates and three model isometries of the hyperboloid. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Real
namespace Lengths.Hyp

def vec (a b c : ℝ) : V := ![a,b,c]
@[simp] theorem vec0 (a b c : ℝ) : vec a b c 0 = a := rfl
@[simp] theorem vec1 (a b c : ℝ) : vec a b c 1 = b := rfl
@[simp] theorem vec2 (a b c : ℝ) : vec a b c 2 = c := rfl

theorem vec_ext {v w : V} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[simp] theorem vec_eta (p : V) : vec (p 0) (p 1) (p 2) = p := vec_ext rfl rfl rfl
@[simp] theorem vec_zero : vec 0 0 0 = 0 := vec_ext rfl rfl rfl

theorem dot3 (p q : V) : p ⬝ᵥ q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 :=
  Fin.sum_univ_three _

@[fun_prop] theorem smooth_vec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} {n : WithTop ℕ∞}
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c) :
    ContDiff ℝ n (fun p => vec (a p) (b p) (c p)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

def rad (x y : ℝ) := √(1 + x^2 + y^2)
theorem rad_pos (x y : ℝ) : 0 < rad x y := by unfold rad; positivity
theorem rad_sq (x y : ℝ) : rad x y ^ 2 = 1 + x^2 + y^2 := Real.sq_sqrt (by positivity)
theorem rad_swap (x y : ℝ) : rad x y = rad y x := by unfold rad; rw [add_right_comm]
@[simp] theorem rad_zero : rad 0 0 = 1 := by norm_num [rad]

def cyl (t x y : ℝ) : V := vec (rad x y * sinh t) x y
def tau (p : V) := log ((time p + p 0) / rad (p 1) (p 2))

@[simp] theorem cyl_0 (t x y : ℝ) : cyl t x y 0 = rad x y * sinh t := rfl
@[simp] theorem cyl_1 (t x y : ℝ) : cyl t x y 1 = x := rfl
@[simp] theorem cyl_2 (t x y : ℝ) : cyl t x y 2 = y := rfl
@[simp] theorem cyl_zero : cyl 0 0 0 = 0 := by simp [cyl]

theorem time_cyl (t x y : ℝ) : time (cyl t x y) = rad x y * cosh t := by
  have h : time (cyl t x y)^2 = (rad x y * cosh t)^2 := by
    rw [time_sq, dot3, cyl_0, cyl_1, cyl_2, mul_pow, ← sq (rad x y * sinh t),
        mul_pow, sinh_sq, rad_sq]
    ring
  exact (sq_eq_sq₀ (time_pos _).le (mul_pos (rad_pos _ _) (cosh_pos _)).le).mp h

theorem time_plus_pos (p : V) : 0 < time p + p 0 := by
  have h := time_sq p
  rw [dot3] at h
  nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), time_pos p]

theorem time_prod (p : V) : (time p + p 0) * (time p - p 0) = rad (p 1) (p 2) ^ 2 := by
  rw [← sq_sub_sq, time_sq, dot3, rad_sq]
  ring

@[simp] theorem tau_cyl (t x y : ℝ) : tau (cyl t x y) = t := by
  rw [tau, time_cyl, cyl_0, cyl_1, cyl_2, ← mul_add, cosh_add_sinh,
      mul_div_cancel_left₀ _ (rad_pos x y).ne', log_exp]

@[simp] theorem cyl_tau (p : V) : cyl (tau p) (p 1) (p 2) = p := by
  refine vec_ext ?_ rfl rfl
  have h : exp (tau p) = (time p + p 0) / rad (p 1) (p 2) :=
    exp_log (div_pos (time_plus_pos p) (rad_pos _ _))
  have h' : exp (-tau p) = (time p - p 0) / rad (p 1) (p 2) := by
    rw [exp_neg, h, inv_div]
    apply (div_eq_div_iff (time_plus_pos p).ne' (rad_pos _ _).ne').mpr
    rw [← sq, mul_comm (time p - p 0), time_prod]
  rw [cyl_0, Real.sinh_eq, h, h']
  have hr := (rad_pos (p 1) (p 2)).ne'
  field_simp
  ring

theorem smooth_tau {n : WithTop ℕ∞} : ContDiff ℝ n tau := by
  have hu : ContDiff ℝ n (fun p : V => rad (p 1) (p 2)) := by
    apply ContDiff.sqrt
    · fun_prop
    · intro p
      positivity
  exact ((smooth_time.add (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).div hu
    (fun p => (rad_pos _ _).ne')).log
    (fun p => (div_pos (time_plus_pos _) (rad_pos _ _)).ne')

end Lengths.Hyp
