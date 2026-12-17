import KLP.Shell.Walk
import KLP.Shell.Patch
import KLP.Shell.Counting

/-! Uniform lower bound from a compact covering. -/
open KLP.Haar KLP.Exterior MeasureTheory Metric Set
open scoped ENNReal QuotientGroup KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

theorem covered_integral {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]
    {K : Set (G 7)} (hK : IsCompact K) (hr : ∀ x : G 7, ∃ g ∈ Γ, g⁻¹*x ∈ K)
    {F : G 7 → ℝ} (hF : Integrable F (haarG 7))
    {S : Finset (G 7)} {w : G 7 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ x, F x ≠ 0 → ∀ g ∈ Γ, g⁻¹*x ∈ K → g ∈ S ∧ F x ≤ w g) :
    (∫ x, F x ∂haarG 7) ≤ (haarG 7).real K * ∑ g ∈ S, w g := by
  let μ := haarG 7
  let _ : μ.IsHaarMeasure := haarG_haar Γ
  let V (g : G 7) := (fun x : G 7 => g⁻¹ * x) ⁻¹' K
  let W (g : G 7) := (V g).indicator (fun _ => w g)
  have hm (g) : MeasurableSet (V g) := (measurable_const_mul _) hK.measurableSet
  have hv (g) : μ (V g) = μ K := measure_preimage_mul μ _ _
  have hi (g) : Integrable (W g) μ := by
    unfold W
    rw [integrable_indicator_iff (hm g)]
    exact integrableOn_const (by rw [hv]; exact hK.measure_lt_top.ne)
  have he : (∫ x, ∑ g ∈ S, W g x ∂μ) = μ.real K * ∑ g ∈ S, w g := by
    rw [integral_finsetSum S (fun g _ => hi g), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold W
    rw [integral_indicator_const _ (hm i), measureReal_def, measureReal_def, hv, smul_eq_mul]
  rw [← he]
  refine integral_mono hF (integrable_finsetSum S (fun i _ => hi i)) (fun x => ?_)
  have hp (g : G 7) (_hg : g ∈ S) : 0 ≤ W g x :=
    Set.indicator_nonneg (fun _ _ => hw g) _
  by_cases hx : F x = 0
  · rw [hx]
    exact Finset.sum_nonneg hp
  obtain ⟨g,hg,hm⟩ := hr x
  obtain ⟨hS,hle⟩ := hb x hx g hg hm
  refine le_trans ?_ (Finset.single_le_sum hp hS)
  unfold W
  rw [Set.indicator_of_mem (show x ∈ V g from hm)]
  exact hle

theorem Regular.antitone {s : Weight 7} {ρ : ℝ} (h : Regular s ρ) (hρ : 0 ≤ ρ) :
    Antitone (height s) := by
  intro i j hij
  rcases hij.eq_or_lt with h'|h'
  · exact h' ▸ le_rfl
  · exact sub_nonneg.mp (hρ.trans (h i j h'))

theorem patch_ne {b : Weight 7} {L : ℝ} {x : G 7} (hx : patch b L x ≠ 0) :
    ‖weight (pPart x) - b‖ ≤ L/2 ∧ ‖nAfter (pPart x)‖ ≤ 1/2 ∧
    patch b L x ≤ Real.exp (-delta (weight (pPart x))) := by
  unfold patch compensated tile at hx ⊢
  have he := right_ne_zero_of_mul hx
  refine ⟨box_ne (left_ne_zero_of_mul he), ?_, ?_⟩
  · simpa only [sub_zero] using box_ne (right_ne_zero_of_mul he)
  · exact mul_le_of_le_one_right (Real.exp_pos _).le
      ((mul_le_of_le_one_right (box_bounds _ _ _).1 (box_bounds _ _ _).2).trans
        (box_bounds _ _ _).2)

theorem patch_profile :
    ∃ D : ℝ, ∀ (b : Weight 7) (L : ℝ), Regular b (2*L) →
      ∀ x : G 7, patch b L x ≠ 0 → ‖kappa x - weight (pPart x)‖ ≤ D := by
  have hf : Continuous fun v : NCoords 7 => kappa (unipotent v).val :=
    continuous_kappa.comp (continuous_subtype_val.comp (continuous_unipotent 7))
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : NCoords 7) (1/2)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨D,fun b L hb x hx => ?_⟩
  obtain ⟨ht,hn,_⟩ := patch_ne hx
  have ha := (hb.near (weight (pPart x))).antitone (by linarith)
  have h1 := gauge.mul_right (a (weight (pPart x))).val (unipotent (nAfter (pPart x))).val
  rw [← Subgroup.coe_mul, a_nAfter, profile_pPart, kappa_diag _ ha] at h1
  refine h1.trans (hD (nAfter (pPart x)) ?_)
  exact mem_closedBall.mpr (le_trans (dist_zero_right _).le hn)

structure Covering (Γ : Subgroup (G 7)) (A C : ℝ) : Prop where
  one_le : 1 ≤ A
  pos : 0 < C
  bound : ∀ (b : Weight 7) (L : ℝ), A ≤ L → Regular b (2*L) →
    ∀ S : Finset (G 7), (∀ g ∈ Γ, ‖kappa g-b‖ ≤ L → g ∈ S) →
      L ^ 6 ≤ C * ∑ g ∈ S, Real.exp (-delta (kappa g))

theorem exists_covering (Γ : Subgroup (G 7)) [DiscreteTopology Γ]
    [CompactSpace (G 7 ⧸ Γ)] : ∃ A C, Covering Γ A C := by
  obtain ⟨K,hK,_,hr⟩ := compact_representatives Γ
  obtain ⟨D,hD⟩ := patch_profile
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_kappa.continuousOn
  let c := Real.exp (12*(B+D))
  have hc : 0 < c := Real.exp_pos _
  refine ⟨max 1 (2*(B+D)), (1+(haarG 7).real K)*c, le_max_left _ _,
    mul_pos (add_pos_of_pos_of_nonneg zero_lt_one measureReal_nonneg) hc, ?_⟩
  intro b L hL hb S hS
  have hw (g : G 7) : 0 ≤ c * Real.exp (-delta (kappa g)) :=
    mul_nonneg hc.le (Real.exp_pos _).le
  have h1 : 1 ≤ L := (le_max_left _ _).trans hL
  have h2 : 2*(B+D) ≤ L := (le_max_right _ _).trans hL
  rw [← patch_integral b (show 0 ≤ L by linarith)]
  refine le_trans (covered_integral (S := S) hK hr (patch_integrable _ _) hw ?_) ?_
  · intro x hx g hgΓ hg
    have he : ‖kappa g - kappa x‖ ≤ B := by
      rw [norm_sub_rev]
      have hm := gauge.mul_right g (g⁻¹*x)
      rw [mul_inv_cancel_left] at hm
      exact hm.trans (hB _ hg)
    have ht := (norm_sub_le_norm_sub_add_norm_sub (kappa g) (kappa x) (weight (pPart x))).trans
      (add_le_add he (hD _ _ hb x hx))
    constructor
    · apply hS g hgΓ
      exact (norm_sub_le_norm_sub_add_norm_sub _ (weight (pPart x)) _).trans
        ((add_le_add ht (patch_ne hx).1).trans (by linarith))
    · refine (patch_ne hx).2.2.trans ?_
      have hd := (abs_delta_sub_le _ _).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
      unfold c
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [abs_sub_le_iff.mp hd]
  · rw [← Finset.mul_sum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hc.le) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

end KLP.Shell
