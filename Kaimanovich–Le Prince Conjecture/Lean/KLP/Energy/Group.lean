import KLP.Energy.Last

/-! A group-square estimate localized at the output of the walk. -/
open KLP.Haar KLP.Exterior KLP.Energy MeasureTheory Set
open scoped KLP.Haar.Borel QuotientGroup
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L C a : ℝ} (w : Walk Γ R L)

def square (n : ℕ) (g : G 7) :=
  w.coeff n g ^ 2 * Real.exp (delta (kappa g))

theorem square_nonneg (n : ℕ) (g : G 7) : 0 ≤ w.square n g :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem square_inv (n : ℕ) (g : G 7) : w.square n g⁻¹ = w.square n g := by
  rw [square, coeff_inv, gauge.delta_inv]
  rfl

def part (n : ℕ) (g : G 7) := (goodOut g).indicator
  (fun k => w.square n g * pushDensity g (fun _ => 1) k)

theorem integrable_part (n : ℕ) (g : G 7) : Integrable (w.part n g) (rotationHaar 7) :=
  ((integrable_rotation (continuous_pushDensity g (f := fun _ => 1) continuous_const)).const_mul
    (w.square n g)).indicator (goodOut_closed g).measurableSet

theorem integral_part [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]
    (n : ℕ) (g : G 7) {U : Set (rotations 7)} (hU : goodOut g ⊆ U) :
    (∫ k in U, w.part n g k ∂rotationHaar 7) =
      w.square n g * (rotationHaar 7).real (good g) := by
  rw [part, setIntegral_indicator (goodOut_closed _).measurableSet, inter_eq_self_of_subset_right hU,
    integral_const_mul, setIntegral_pushDensity Γ g _ (goodOut_closed _).measurableSet,
    goodOut_act, setIntegral_one_eq_measureReal]

variable {w}

theorem part_le (hb : Bounds w C) (ha : 0 < a) (hw : 24*a*(7*R) ≤ L)
    (n : ℕ) (g : G 7) (k : rotations 7) :
    w.part (n+1) g k ≤ testCost C a * (L^6)⁻¹ *
      ∑ h ∈ w.products n, w.term (n+1) g k * w.term n h k * kernel a L (tOut g k - tOut h k) := by
  by_cases hk : k ∈ goodOut g
  · rw [part, indicator_of_mem hk, square, pushDensity, mul_one]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
      (last_step hb ha hw n g k hk) (w.term_nonneg (n+1) g k)).trans_eq ?_)
    · rw [term]
      ring
    · rw [mul_left_comm]
      simp only [Finset.mul_sum, mul_assoc]
  · rw [part, indicator_of_notMem hk]
    exact mul_nonneg (mul_nonneg (testCost_nonneg hb.pos.le _) (by positivity))
      (Finset.sum_nonneg (fun _ _ => mul_nonneg
        (mul_nonneg (w.term_nonneg _ _ _) (w.term_nonneg _ _ _)) (kernel_nonneg _ _ _)))


theorem parts_le (hb : Bounds w C) (ha : 0 < a) (hw : 24*a*(7*R) ≤ L)
    (n : ℕ) {S : Finset (G 7)} (hS : S ⊆ w.products (n+1)) (k : rotations 7) :
    ∑ g ∈ S, w.part (n+1) g k ≤
      testCost C a * (L^6)⁻¹ * (w.angular a (n+1) k + w.angular a n k) := by
  refine (Finset.sum_le_sum (fun g _ => part_le hb ha hw n g k)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (w.crossed_le a (n+1) n k))
    (mul_nonneg (testCost_nonneg hb.pos.le _) (by positivity))
  exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg
      (mul_nonneg (w.term_nonneg _ _ _) (w.term_nonneg _ _ _)) (kernel_nonneg _ _ _)

theorem group_square [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]
    (hb : Bounds w C) (ha : 0 < a) (hw : 24*a*(7*R) ≤ L)
    {c : ℝ} (hc : 0 < c) (hc' : ∀ g : G 7, c ≤ (rotationHaar 7).real (good g))
    (n : ℕ) {S : Finset (G 7)} (hS : S ⊆ w.products (n+1))
    {U : Set (rotations 7)} (hU : ∀ g ∈ S, goodOut g ⊆ U) :
    (∑ g ∈ S, w.square (n+1) g) ≤
      (testCost C a / c) * (L^6)⁻¹ *
      ((∫ k in U, w.angular a (n+1) k ∂rotationHaar 7) +
       (∫ k in U, w.angular a n k ∂rotationHaar 7)) := by
  have hi (g : G 7) (_ : g ∈ S) := (w.integrable_part (n+1) g).restrict (s := U)
  have ha₁ := (w.angular_integrable a (n+1)).restrict (s := U)
  have ha₂ := (w.angular_integrable a n).restrict (s := U)
  have hp := integral_mono (integrable_finsetSum S hi)
    ((ha₁.add ha₂).const_mul (testCost C a * (L^6)⁻¹))
    (parts_le hb ha hw n hS)
  rw [integral_finsetSum S hi, integral_const_mul, integral_add' ha₁ ha₂] at hp
  rw [← mul_le_mul_iff_left₀ hc, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun g hg => ?_) (hp.trans_eq ?_)
  · rw [w.integral_part _ _ (hU g hg)]
    exact mul_le_mul_of_nonneg_left (hc' g) (w.square_nonneg _ _)
  · field_simp

end KLP.Shell.Walk
