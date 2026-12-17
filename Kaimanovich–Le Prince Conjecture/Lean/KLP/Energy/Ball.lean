import KLP.Products.Dual
import KLP.Exterior.Ball

/-! Upper bounds for hitting small flag balls. -/
open KLP.Haar KLP.Exterior KLP.Scalar MeasureTheory
open scoped KLP.Haar.Borel QuotientGroup
set_option autoImplicit false
noncomputable section
namespace KLP.Energy

def bump (x : K) (T : ℝ) (y : K) := max (2 - Real.exp T * flagDist x y) 0

theorem bump_nonneg (x : K) (T : ℝ) (y : K) : 0 ≤ bump x T y :=
  le_max_right _ _

theorem bump_one (x : K) (T : ℝ) (y : K) (hy : y ∈ flagBall x (Real.exp (-T))) :
    1 ≤ bump x T y := by
  refine le_trans ?_ (le_max_left _ _)
  have h := mul_le_mul_of_nonneg_left (show flagDist x y ≤ _ from hy) (Real.exp_pos T).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

theorem bump_continuous (x : K) (T : ℝ) : Continuous (bump x T) :=
  (continuous_const.sub (continuous_const.mul
    (continuous_flagDist.comp (continuous_const.prodMk continuous_id)))).max continuous_const

theorem dist_le_sep (x y : K) : flagDist x y ≤ 12 * sep x y := by
  have hn := flagDist_nonneg x y
  change _ ≤ 12 * flagDist x y ^ (1/8:ℝ)
  rcases le_total (flagDist x y) 1 with h|h
  · have hs := Real.self_le_rpow_of_le_one hn h (by norm_num : (1/8:ℝ) ≤ 1)
    linarith
  · have hs := Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/8)
    linarith [flagDist_le x y]

theorem bump_holder (x : K) (T : ℝ) :
    Holder (bump x T) (Real.exp T * 12) := by
  intro y z
  rw [Real.norm_eq_abs, bump, bump]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (dist_le_sep y z)) (Real.exp_pos _).le
  rw [abs_le]
  have hh := flagDist_triangle x z y
  rw [flagDist_symm z y] at hh
  constructor <;> linarith [flagDist_triangle x y z]


def VolumeBound (B : ℝ) := ∀ (x : K) (r : ℝ), 0 ≤ r →
    (rotationHaar 7).real (flagBall x r) ≤ B * r ^ 21

theorem volumeBound : ∃ B : ℝ, 0 < B ∧ VolumeBound B := flagBall_bound_real

theorem bump_mean {B : ℝ} (hB : VolumeBound B) (x : K) (T : ℝ) :
    (∫ y, bump x T y ∂rotationHaar 7) ≤ (2^22 * B) * Real.exp (-T) ^ 21 := by
  let E := flagBall x (2*Real.exp (-T))
  have hm : MeasurableSet E := (flagBall_closed _ _).measurableSet
  have he (y : K) : bump x T y ≤ E.indicator (fun _ => (2:ℝ)) y := by
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, bump, max_le_iff]
      exact ⟨sub_le_self _ (mul_nonneg (Real.exp_pos _).le (flagDist_nonneg _ _)), by norm_num⟩
    · rw [Set.indicator_of_notMem hy, bump, max_le_iff]
      have h := mul_le_mul_of_nonneg_left
        (le_of_not_ge (show ¬flagDist x y ≤ 2 * Real.exp (-T) from hy)) (Real.exp_pos T).le
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      exact ⟨by linarith, le_rfl⟩
  refine (integral_mono (integrable_rotation (bump_continuous _ _))
    ((integrable_const _).indicator hm) he).trans ?_
  rw [integral_indicator_const _ hm, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hB x _ (by positivity)) zero_le_two).trans_eq ?_
  ring

theorem primal_ball {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]
    {R L C B T : ℝ} {w : Shell.Walk Γ R L} (hb : Shell.Bounds w C) (hc : C ≤ Real.exp (R/32))
    (hB : VolumeBound B) (s : ℕ) (hs : 704*T ≤ R*s) (x y : K) :
    (primal w)^[s] (bump x T) y ≤
      C ^ s * (2 ^ 22 * B + 144) * Real.exp (-T) ^ 21 := by
  have hc1 := one_le_pow₀ hb.one_le (n := s)
  have hn := hb.pos
  refine (Shell.Walk.iter_uniform hb hc (by positivity) (bump_continuous x T)
    (bump_nonneg _ _) (bump_holder _ _) s y).trans ?_
  have he : Real.exp (-R*s/32) * Real.exp T ≤ Real.exp (-T) ^ 21 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have he' := he.trans (le_mul_of_one_le_left (by positivity) hc1)
  linarith [mul_le_mul_of_nonneg_left (bump_mean hB x T) (show 0 ≤ C^s by positivity)]

end KLP.Energy
