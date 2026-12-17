import Problem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
The future hyperboloid parametrized by its three spatial coordinates.
All pairings of four-vectors use signature (-,+,+,+).
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace Lengths.Hyp

abbrev V := Vec 3
abbrev A := ℝ × V

theorem dot_nn (v : V) : 0 ≤ v ⬝ᵥ v := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem dot_pos {v : V} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  (dot_nn v).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

theorem dot_sq_le (v w : V) : (v ⬝ᵥ w)^2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

theorem norm_sq_le_dot (v : V) : ‖v‖^2 ≤ v ⬝ᵥ v := by
  have h : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [sq]
    exact Finset.single_le_sum (f := fun j => v j * v j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (dot_nn v)).mp h

theorem dot_le_norm_sq (v : V) : v ⬝ᵥ v ≤ 3 * ‖v‖^2 := by
  have h (i : Fin 3) : v i * v i ≤ ‖v‖^2 := by
    have hv := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at hv
    nlinarith [sq_abs (v i), abs_nonneg (v i)]
  unfold dotProduct
  rw [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

def time (x : V) : ℝ := Real.sqrt (1 + x ⬝ᵥ x)
def pt (x : V) : A := (time x, x)
def lor (x y : A) : ℝ := x.2 ⬝ᵥ y.2 - x.1 * y.1
def tan (x v : V) : A := (x ⬝ᵥ v / time x, v)
def gH (x v w : V) : ℝ := v ⬝ᵥ w - (x ⬝ᵥ v) * (x ⬝ᵥ w) / (1 + x ⬝ᵥ x)

theorem time_base_pos (x : V) : 0 < 1 + x ⬝ᵥ x := by linarith [dot_nn x]

theorem time_sq (x : V) : time x ^ 2 = 1 + x ⬝ᵥ x :=
  Real.sq_sqrt (time_base_pos x).le

theorem time_pos (x : V) : 0 < time x := Real.sqrt_pos.mpr (time_base_pos x)

theorem one_le_time (x : V) : 1 ≤ time x := by
  nlinarith [time_sq x, time_pos x, dot_nn x]

@[simp] theorem time_zero : time 0 = 1 := by simp [time]
@[simp] theorem pt_snd (x : V) : (pt x).2 = x := rfl
@[simp] theorem pt_fst (x : V) : (pt x).1 = time x := rfl
@[simp] theorem tan_snd (x u : V) : (tan x u).2 = u := rfl
@[simp] theorem tan_fst (x u : V) : (tan x u).1 = x ⬝ᵥ u / time x := rfl

theorem lor_comm (x y : A) : lor x y = lor y x := by
  rw [lor, lor, dotProduct_comm, mul_comm]

theorem lor_add (x y z : A) : lor x (y + z) = lor x y + lor x z := by
  simp only [lor, Prod.fst_add, Prod.snd_add, dotProduct_add]
  ring

theorem lor_sub (x y z : A) : lor x (y - z) = lor x y - lor x z := by
  simp only [lor, Prod.fst_sub, Prod.snd_sub, dotProduct_sub]
  ring

theorem lor_smul (x y : A) (r : ℝ) : lor x (r • y) = r * lor x y := by
  simp only [lor, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
  ring

@[simp] theorem lor_pt (x : V) : lor (pt x) (pt x) = -1 := by
  simp only [lor, pt_fst, pt_snd]
  linarith [time_sq x]

@[simp] theorem lor_pt_tan (x v : V) : lor (pt x) (tan x v) = 0 := by
  simp only [lor, pt_fst, pt_snd, tan_fst, tan_snd, mul_div_cancel₀ _ (time_pos x).ne',
    sub_self]

@[simp] theorem lor_tan (x v w : V) : lor (tan x v) (tan x w) = gH x v w := by
  simp only [lor, tan_fst, tan_snd, gH, div_mul_div_comm, ← sq, time_sq]

theorem pt_of_lor {x : A} (hl : lor x x = -1) (hp : 0 < x.1) : pt x.2 = x := by
  have h : 1 + x.2 ⬝ᵥ x.2 = x.1^2 := by unfold lor at hl; linarith
  exact Prod.ext (by simp only [pt_fst, time, h, Real.sqrt_sq hp.le]) rfl

theorem tan_of_lor {x : V} {u : A} (h : lor (pt x) u = 0) : tan x u.2 = u := by
  refine Prod.ext ?_ rfl
  simp only [lor, pt_fst, pt_snd] at h
  rw [tan_fst, div_eq_iff (time_pos x).ne', mul_comm]
  exact sub_eq_zero.mp h

theorem gH_sym (x : V) : SymBil (gH x) := by
  refine ⟨fun v w => ?_, fun v w z => ?_, fun r v w => ?_⟩
  · rw [gH, gH, dotProduct_comm v w, mul_comm (x ⬝ᵥ v)]
  · simp only [gH, add_dotProduct, dotProduct_add]
    ring
  · simp only [gH, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring

theorem gH_lower (x v : V) : v ⬝ᵥ v ≤ (1 + x ⬝ᵥ x) * gH x v v := by
  unfold gH
  rw [mul_sub, mul_div_cancel₀ _ (time_base_pos x).ne']
  nlinarith [dot_sq_le x v]

theorem gH_pos (x : V) {v : V} (hv : v ≠ 0) : 0 < gH x v v := by
  exact pos_of_mul_pos_right ((dot_pos hv).trans_le (gH_lower x v)) (time_base_pos x).le

end Lengths.Hyp

namespace Lengths.Hyp

def dotL : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun u => LinearMap.toContinuousLinearMap
      {toFun := fun v => u ⬝ᵥ v
       map_add' := dotProduct_add u
       map_smul' := fun r v => dotProduct_smul r u v}
    map_add' := fun u v => ContinuousLinearMap.ext fun w => add_dotProduct u v w
    map_smul' := fun r u => ContinuousLinearMap.ext fun w => smul_dotProduct r u w }

theorem dotL_apply (v w : V) : dotL v w = v ⬝ᵥ w := rfl

@[fun_prop] theorem smooth_dot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → V} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => f p ⬝ᵥ g p) :=
  (dotL.contDiff.comp hf).clm_apply hg

@[fun_prop] theorem smooth_lor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → A} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p => lor (f p) (g p)) :=
  (smooth_dot hf.snd hg.snd).sub (hf.fst.mul hg.fst)

@[fun_prop] theorem smooth_time {n : WithTop ℕ∞} : ContDiff ℝ n time :=
  (contDiff_const.add (smooth_dot contDiff_id contDiff_id)).sqrt fun x => (time_base_pos x).ne'

@[fun_prop] theorem smooth_pt {n : WithTop ℕ∞} : ContDiff ℝ n pt :=
  smooth_time.prodMk contDiff_id

theorem diff_pt : Differentiable ℝ pt :=
  (smooth_pt (n := ∞)).differentiable (by simp)

theorem fderiv_pt (x v : V) : fderiv ℝ pt x v = tan x v := by
  have h : HasFDerivAt (fun y : V => 1 + y ⬝ᵥ y) (dotL x + dotL.flip x) x := by
    simpa using! ((dotL.hasFDerivAt (x := x)).clm_apply
      (hasFDerivAt_id x)).const_add (1 : ℝ)
  have hp := (h.sqrt (time_base_pos x).ne').prodMk (hasFDerivAt_id x)
  change HasFDerivAt pt _ x at hp
  rw [hp.fderiv]
  refine Prod.ext ?_ rfl
  change 1 / (2 * time x) * (x ⬝ᵥ v + v ⬝ᵥ x) = x ⬝ᵥ v / time x
  rw [dotProduct_comm v x]
  ring

theorem gH_contDiff (v w : V) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => gH x v w) :=
  contDiff_const.sub (((smooth_dot contDiff_id contDiff_const).mul
    (smooth_dot contDiff_id contDiff_const)).div
      (contDiff_const.add (smooth_dot contDiff_id contDiff_id))
      (fun x => (time_base_pos x).ne'))

@[simp] theorem gH_zero (v w : V) : gH 0 v w = v ⬝ᵥ w := by simp [gH]

theorem lor_time_bound (x y : V) : lor (pt x) (pt y) ≤ -1 := by
  have h : 1 + x ⬝ᵥ y ≤ time x * time y := by
    have hc := dot_sq_le x y
    have hxy := dot_nn (x - y)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x] at hxy
    have hs : (1 + x ⬝ᵥ y)^2 ≤ (time x * time y)^2 := by
      rw [mul_pow, time_sq, time_sq]
      nlinarith
    exact le_of_sq_le_sq hs (mul_pos (time_pos _) (time_pos _)).le
  simp only [lor, pt_fst, pt_snd]
  linarith

end Lengths.Hyp
