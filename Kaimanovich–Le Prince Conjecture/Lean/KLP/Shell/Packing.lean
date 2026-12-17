import KLP.Haar.HaarG
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Convert a finite sum over a lattice into a Haar integral. One choice of
right translates works for the primal and dual estimates, by indexing the
latter with lattice inverses. -/
open KLP.Haar Set Topology MeasureTheory
open scoped ENNReal QuotientGroup Pointwise KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

variable {d : ℕ} {Γ : Subgroup (G d)} {U : Set (G d)}

structure Separated (Γ : Subgroup (G d)) (U : Set (G d)) : Prop where
  compact : IsCompact U
  nhds : U ∈ 𝓝 1
  unique : ∀ a ∈ U, ∀ b ∈ U, a⁻¹ * b ∈ Γ → a = b

theorem exists_separated (Γ : Subgroup (G d)) [DiscreteTopology Γ] :
    ∃ U, Separated Γ U := by
  obtain ⟨O,hO,hΓ⟩ : ∃ O : Set (G d), IsOpen O ∧ O ∩ (Γ : Set (G d)) = {1} :=
    discreteTopology_subtype_iff'.mp (inferInstance : DiscreteTopology Γ) 1 Γ.one_mem
  have h1 : (1 : G d) ∈ O :=
    (show (1 : G d) ∈ O ∩ (Γ : Set (G d)) from hΓ.symm ▸ mem_singleton _).1
  obtain ⟨V,hV,hvc,hvi,hsub⟩ := exists_closed_nhds_one_inv_eq_mul_subset (hO.mem_nhds h1)
  obtain ⟨W,hW,hw⟩ := exists_compact_mem_nhds (1 : G d)
  refine ⟨W ∩ V, hW.inter_right hvc, Filter.inter_mem hw hV, fun a ha b hb h => ?_⟩
  have hi : a⁻¹ ∈ V := by
    rw [← hvi, mem_inv, inv_inv]
    exact ha.2
  have he : a⁻¹ * b ∈ O ∩ (Γ : Set (G d)) :=
    ⟨hsub (Set.mem_mul.mpr ⟨_,hi,_,hb.2,rfl⟩),h⟩
  rw [hΓ, mem_singleton_iff, inv_mul_eq_one] at he
  exact he

theorem Separated.pos (h : Separated Γ U) : 0 < (haarG d).real U :=
  ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds (haarG d) h.nhds).ne'
    h.compact.measure_lt_top.ne

theorem Separated.eq_of_mem (h : Separated Γ U) {g g' : G d} (hg : g ∈ Γ) (hg' : g' ∈ Γ)
    {k x : G d} (hx : x * (g*k)⁻¹ ∈ U) (hx' : x * (g'*k)⁻¹ ∈ U) : g = g' := by
  have hr : (x * (g*k)⁻¹)⁻¹ * (x * (g'*k)⁻¹) = g * g'⁻¹ := by
    simp [mul_inv_rev, mul_assoc]
  have he := h.unique _ hx _ hx' (hr.symm ▸ Γ.mul_mem hg (Γ.inv_mem hg'))
  exact mul_right_cancel (inv_injective (mul_left_cancel he))


/-- Use a pointwise majorant on the disjoint sets U g k. All weights are
given on an arbitrary finite index set, allowing both g and its inverse. -/
theorem Separated.sum_le [DiscreteTopology Γ] [CompactSpace (G d ⧸ Γ)]
    (h : Separated Γ U) {ι : Type*} (S : Finset ι) (g : ι → G d)
    (hΓ : ∀ i ∈ S, g i ∈ Γ) (hinj : InjOn g (↑S : Set ι))
    (k : G d) (w : ι → ℝ) {F : G d → ℝ}
    (hF : Integrable F (haarG d)) (hp : ∀ x, 0 ≤ F x)
    (hb : ∀ i ∈ S, ∀ y ∈ U, w i ≤ F (y * (g i * k))) :
    (haarG d).real U * ∑ i ∈ S, w i ≤ ∫ x, F x ∂haarG d := by
  classical
  let μ := haarG d
  let _ : μ.IsMulRightInvariant := haarG_right Γ
  let V (i : ι) := (fun x : G d => x * (g i*k)⁻¹) ⁻¹' U
  let W (i : ι) := (V i).indicator (fun _ => w i)
  have hm (i) : MeasurableSet (V i) :=
    (measurable_mul_const _) h.compact.measurableSet
  have hv (i) : μ (V i) = μ U := measure_preimage_mul_right μ _ _
  have hi (i) : Integrable (W i) μ := by
    unfold W
    rw [integrable_indicator_iff (hm i)]
    exact integrableOn_const (by rw [hv]; exact h.compact.measure_lt_top.ne)
  have he : (∫ x, ∑ i ∈ S, W i x ∂μ) = μ.real U * ∑ i ∈ S, w i := by
    rw [integral_finsetSum S (fun i _ => hi i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold W
    rw [integral_indicator_const _ (hm i), measureReal_def, measureReal_def, hv, smul_eq_mul]
  rw [← he]
  refine integral_mono (integrable_finsetSum S (fun i _ => hi i)) hF (fun x => ?_)
  by_cases hx : ∃ i ∈ S, x ∈ V i
  · obtain ⟨i,hiS,hx⟩ := hx
    unfold W
    rw [Finset.sum_eq_single_of_mem i hiS, Set.indicator_of_mem hx]
    · simpa only [inv_mul_cancel_right] using hb i hiS (x * (g i*k)⁻¹) hx
    · intro j hj hne
      refine Set.indicator_of_notMem (fun hxj => hne ?_) _
      exact hinj hj hiS (h.eq_of_mem (hΓ j hj) (hΓ i hiS) hxj hx)
  · rw [Finset.sum_eq_zero (fun i hiS =>
      Set.indicator_of_notMem (fun hxi => hx ⟨i,hiS,hxi⟩) _)]
    exact hp x

end KLP.Shell
