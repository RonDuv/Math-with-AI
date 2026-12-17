import Lengths.CylinderFrames

/-! A parabolic chart with an exact contracting and expanding unit congruence.
The off-axis normalizations are chosen for exact matching under parabolic translations. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Real
namespace Lengths.Hyp

def pf (x y : ℝ) := log ((1+x^2*(1+y^2)) / rad (x*(1+y^2)) y)
def para (t x y : ℝ) := cyl (t + pf x y) (x*(1+y^2)) y
def plus (p : A) := p.1 + p.2 0
def minus (p : A) := p.1 - p.2 0

@[simp] theorem pf_zero : pf 0 0 = 0 := by norm_num [pf]
theorem para_zero (t : ℝ) : para t 0 0 = cyl t 0 0 := by simp [para]
theorem para_cyl (t x y : ℝ) : para t x y = cyl (t + pf x y) (x*(1+y^2)) y := rfl

@[simp] theorem para_1 (t x y : ℝ) : para t x y 1 = x * (1 + y^2) := rfl
@[simp] theorem para_2 (t x y : ℝ) : para t x y 2 = y := rfl

theorem plus_cyl (t x y : ℝ) : plus (pt (cyl t x y)) = rad x y * exp t := by
  rw [plus, pt_fst, time_cyl, pt_snd, cyl_0, ← mul_add, cosh_add_sinh]

theorem minus_cyl (t x y : ℝ) : minus (pt (cyl t x y)) = rad x y * exp (-t) := by
  rw [minus, pt_fst, time_cyl, pt_snd, cyl_0, ← mul_sub, cosh_sub_sinh]

theorem plus_para (t x y : ℝ) : plus (pt (para t x y)) = exp t * (1+x^2*(1+y^2)) := by
  have hr := rad_pos (x*(1+y^2)) y
  rw [para, plus_cyl, exp_add, pf, exp_log (by positivity)]
  field_simp

theorem minus_para (t x y : ℝ) : minus (pt (para t x y)) = exp (-t) * (1+y^2) := by
  have hr := rad_pos (x*(1+y^2)) y
  have he : 0 < 1 + x^2 * (1+y^2) := by positivity
  rw [para, minus_cyl, neg_add, exp_add, exp_neg (pf x y), pf, exp_log (by positivity),
    inv_div]
  field_simp
  rw [rad_sq]
  ring

theorem pt_para (t x y : ℝ) : pt (para t x y) =
    ((exp t * (1+x^2*(1+y^2)) + exp (-t) * (1+y^2))/2,
      vec ((exp t * (1+x^2*(1+y^2)) - exp (-t) * (1+y^2))/2) (x*(1+y^2)) y) := by
  have h1 := plus_para t x y
  have h2 := minus_para t x y
  unfold plus at h1
  unfold minus at h2
  refine Prod.ext ?_ (vec_ext ?_ rfl rfl) <;> simp only [vec0] <;> linarith

theorem pt_ext {p q : V} (hi : plus (pt p) = plus (pt q))
    (hj : p 1 = q 1) (hk : p 2 = q 2) : p = q := by
  have he : tau p = tau q := by
    change time p + p 0 = time q + q 0 at hi
    rw [tau, hi, hj, hk, ← tau]
  calc
    p = cyl (tau p) (p 1) (p 2) := (cyl_tau p).symm
    _ = q := by rw [he, hj, hk, cyl_tau]

end Lengths.Hyp
