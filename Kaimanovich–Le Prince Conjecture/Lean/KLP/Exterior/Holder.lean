import KLP.Exterior.Contraction
import Mathlib.Analysis.MeanInequalitiesPow

/-! Pointwise fractional powers of the defect estimates. -/
open KLP.Haar
noncomputable section
namespace KLP.Exterior

private theorem exp_diff_le_pow {x y d p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : 0 ≤ d) (h : Real.exp x - Real.exp y ≤ d) :
    (x-y)*p ≤ d^p * Real.exp ((-y)*p) := by
  have hm : Real.exp (x-y) ≤ d * Real.exp (-y) + 1 := by
    rw [Real.exp_sub,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
      add_mul,one_mul,div_mul_cancel₀ _ (Real.exp_pos _).ne']
    exact sub_le_iff_le_add.mp h
  have hr := (Real.rpow_le_rpow (Real.exp_pos _).le hm hp).trans
    (Real.rpow_add_le_add_rpow (mul_nonneg hd (Real.exp_pos _).le) zero_le_one hp hp')
  rw [← Real.exp_mul,Real.mul_rpow hd (Real.exp_pos _).le, ← Real.exp_mul,Real.one_rpow] at hr
  exact le_of_add_le_add_right ((Real.add_one_le_exp _).trans hr)

theorem sigma_sub_holder (g : G 7) (k l : K) (i : Index) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (sigma g k i - sigma g l i) * p ≤
      flagDist k l ^ p * Real.exp ((kappa g i - sigma g l i) * p) := by
  have h := exp_diff_le_pow hp hp' (flagDist_nonneg k l)
    (abs_sub_le_iff.mp (expansion_lipschitz g i k l)).1
  rw [sub_sub_sub_cancel_right,neg_sub] at h
  exact h

theorem sigma_abs_holder (g : G 7) (k l : K) (i : Index) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |sigma g k i - sigma g l i| * p ≤ flagDist k l ^ p *
      (Real.exp (delta (kappa g - sigma g k)/2 * p) +
        Real.exp (delta (kappa g - sigma g l)/2 * p)) := by
  have h (x y : K) := (sigma_sub_holder g x y i hp hp').trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (defect_le_delta g y i) hp))
      (Real.rpow_nonneg (flagDist_nonneg x y) p))
  rcases le_total (sigma g k i) (sigma g l i) with hk|hl
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hk)]
    have ht := h l k
    rw [flagDist_symm l k] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.rpow_nonneg (flagDist_nonneg _ _) _))
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (h k l).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.rpow_nonneg (flagDist_nonneg _ _) _))

theorem sigma_norm_holder (g : G 7) (k l : K) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ‖sigma g k - sigma g l‖ ≤ flagDist k l ^ p *
      (Real.exp (delta (kappa g - sigma g k)/2 * p) +
        Real.exp (delta (kappa g - sigma g l)/2 * p)) / p := by
  have hd := flagDist_nonneg k l
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs,Pi.sub_apply,le_div_iff₀ hp]
  exact sigma_abs_holder _ _ _ _ hp.le hp'

theorem act_dist_holder (g : G 7) {s : ℝ}
    (hs : ∀ j l, j < l → s ≤ height (kappa g) j - height (kappa g) l)
    (k l : K) {p : ℝ} (hp : 0 ≤ p) :
    flagDist (act g k) (act g l) ^ p ≤
      Real.exp (-s*p) * ((Real.exp (delta (kappa g - sigma g k) * p) +
        Real.exp (delta (kappa g - sigma g l) * p))/2) * flagDist k l ^ p := by
  refine (Real.rpow_le_rpow (flagDist_nonneg _ _) (act_dist_delta _ hs k l) hp).trans ?_
  rw [Real.mul_rpow (Real.exp_pos _).le (flagDist_nonneg _ _), ← Real.exp_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (flagDist_nonneg _ _) _)
  generalize delta (kappa g - sigma g k) = x
  generalize delta (kappa g - sigma g l) = y
  rw [show ((x+y)/2-s)*p = -s*p+(x*p/2+y*p/2) by ring,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [Real.exp_add]
  have hsquare (a : ℝ) : Real.exp (a/2)^2 = Real.exp a := by
    rw [sq,← Real.exp_add,add_halves]
  nlinarith [sq_nonneg (Real.exp (x*p/2) - Real.exp (y*p/2)),hsquare (x*p),hsquare (y*p)]

end KLP.Exterior
