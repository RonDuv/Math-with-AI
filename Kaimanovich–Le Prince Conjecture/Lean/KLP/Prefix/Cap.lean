import KLP.Energy.Group

/-! Input majorants on the compact rotation space. Hard restrictions
can be retained up to the final sum over input frames. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory Set
open scoped KLP.Haar.Borel QuotientGroup
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

structure Cap (f : K → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bounded : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, f x ≤ A

theorem continuous_cap {f : K → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) : Cap f := by
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable, hp, max 0 A, le_max_left _ _, fun x =>
    (le_abs_self _).trans ((hA x (mem_univ _)).trans (le_max_right _ _))⟩

namespace Cap
variable {f : K → ℝ} (h : Cap f)
include h

theorem restrict {U : Set K} (hU : MeasurableSet U) : Cap (U.indicator f) := by
  obtain ⟨A,hA,hb⟩ := h.bounded
  exact ⟨h.measurable.indicator hU, indicator_nonneg (fun x _ => h.nonneg x),
    A, hA, fun x => by
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact hb _
      · rw [indicator_of_notMem hx]
        exact hA⟩

theorem integrable : Integrable f (rotationHaar 7) := by
  obtain ⟨A,_,hA⟩ := h.bounded
  exact (integrable_const A).mono' h.measurable.aestronglyMeasurable
    (.of_forall fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _)]; exact hA k)

theorem integrable_push (g : G 7) : Integrable (pushDensity g f) (rotationHaar 7) := by
  obtain ⟨A,_,hA⟩ := h.bounded
  have hm : Measurable (pushDensity g f) := (continuous_jacobian_real g).measurable.mul
    (h.measurable.comp (continuous_act _).measurable)
  refine ((integrable_rotation (continuous_jacobian_real g)).mul_const A).mono'
    hm.aestronglyMeasurable (.of_forall fun k => ?_)
  rw [pushDensity, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (h.nonneg _))]
  exact mul_le_mul_of_nonneg_left (hA _) ENNReal.toReal_nonneg

end Cap


variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]
    {R L : ℝ} (w : Walk Γ R L) (n : ℕ) {S : Finset (G 7)}

theorem integrate_cap {f : K → ℝ} (hf : Integrable f (rotationHaar 7)) (A : ℝ)
    {H : G 7 → K → ℝ} (hH : ∀ g ∈ S, Cap (H g))
    (h : ∀ k, f k ≤ A * ∑ g ∈ S, w.square n g * (jacobian g k).toReal *
      H g (act g⁻¹ k)) :
    (∫ k, f k ∂rotationHaar 7) ≤ A *
      ∫ x, ∑ g ∈ S, w.square n g * H g x ∂rotationHaar 7 := by
  have hi (g : G 7) (hg : g ∈ S) :=
    ((hH _ hg).integrable_push g).const_mul (w.square n g)
  have ho (g : G 7) (hg : g ∈ S) := (hH _ hg).integrable.const_mul (w.square n g)
  refine (integral_mono hf ((integrable_finsetSum S hi).const_mul A) ?_).trans_eq ?_
  · intro k
    simpa only [pushDensity, mul_assoc] using h k
  · rw [integral_const_mul, integral_finsetSum _ hi, integral_finsetSum _ ho]
    refine congrArg (A * ·) (Finset.sum_congr rfl fun g _ => ?_)
    have he := setIntegral_pushDensity Γ g (H g) (U := univ) MeasurableSet.univ
    rw [preimage_univ, setIntegral_univ, setIntegral_univ] at he
    rw [integral_const_mul, integral_const_mul, he]

end KLP.Prefix
