import KLP.Endpoint.Mean

/-! The averaging functional gives an actual measure when the iterates have a common
modulus of absolute continuity. No topology on the underlying measurable space is needed. -/

open MeasureTheory Filter Topology Function
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace KLP.Endpoint

variable {X : Type*} [MeasurableSpace X]
variable {m : Measure X} {μ : ℕ → Measure X} {B : ℝ≥0∞ → ℝ≥0∞}

/-- A common modulus of absolute continuity, imposed only on measurable sets. -/
structure Controls (m : Measure X) (μ : ℕ → Measure X) (B : ℝ≥0∞ → ℝ≥0∞) : Prop where
  finite : m Set.univ ≠ ∞
  zero : B 0 = 0
  cont : ContinuousAt B 0
  bound : ∀ n A, MeasurableSet A → μ n A ≤ B (m A)

theorem Controls.tendsto_empty (h : Controls m μ B) {s : ℕ → Set X}
    (hs : ∀ i, MeasurableSet (s i)) (ha : Antitone s) (he : (⋂ i, s i) = ∅) :
    Tendsto (fun i => mean (fun n => μ n (s i))) atTop (𝓝 0) := by
  have ht := tendsto_measure_iInter_atTop (μ := m) (fun i => (hs i).nullMeasurableSet)
    ha ⟨0, ne_top_of_le_ne_top h.finite (measure_mono (Set.subset_univ _))⟩
  rw [he, measure_empty] at ht
  have hb := h.cont.tendsto.comp ht
  rw [h.zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => zero_le) (fun i => mean_le (fun n => h.bound n _ (hs i)))

theorem Controls.countablyAdditive (h : Controls m μ B) {f : ℕ → Set X}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    mean (fun n => μ n (⋃ i, f i)) = ∑' i, mean (fun n => μ n (f i)) := by
  let U := ⋃ i, f i
  let F (k : ℕ) := ⋃ i ∈ Finset.range k, f i
  have hF (k : ℕ) : MeasurableSet (F k) :=
    MeasurableSet.biUnion (Finset.range k).countable_toSet (fun i _ => hf i)
  have hsub (k : ℕ) : F k ⊆ U :=
    Set.iUnion₂_subset fun i _ => Set.subset_iUnion f i
  have hm : Monotone F := by
    intro k l hkl
    exact Set.iUnion₂_subset fun i hi =>
      Set.subset_iUnion₂ (s := fun j (_ : j ∈ Finset.range l) => f j) i
        (Finset.range_mono hkl hi)
  have hrem : (⋂ k, U \ F k) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hx' := Set.mem_iInter.mp hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hx' 0).1
    exact (hx' (i + 1)).2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩)
  have ht := h.tendsto_empty (s := fun k => U \ F k)
    (fun k => (MeasurableSet.iUnion hf).diff (hF k))
    (fun _ _ hkl => Set.sdiff_subset_sdiff_right (hm hkl)) hrem
  have hs := ht.add (ENNReal.tendsto_nat_tsum (fun i => mean (fun n => μ n (f i))))
  rw [zero_add] at hs
  apply tendsto_nhds_unique (l := (atTop : Filter ℕ)) tendsto_const_nhds
  apply hs.congr'
  refine .of_forall fun k => ?_
  have hsum (n : ℕ) : μ n (F k) = ∑ i ∈ Finset.range k, μ n (f i) :=
    measure_biUnion_finset (hd.set_pairwise _) (fun i _ => hf i)
  have hsplit (n : ℕ) :
      μ n (U \ F k) + (∑ i ∈ Finset.range k, μ n (f i)) = μ n U := by
    simpa only [Set.inter_eq_self_of_subset_right (hsub k), hsum n] using
      measure_sdiff_add_inter (μ := μ n) U (hF k)
  dsimp only
  rw [← mean_sum _ (fun i n => μ n (f i)), ← mean_add]
  exact congrArg mean (funext hsplit)

/-- The Borel-set formula defines a countably additive measure. -/
def Controls.measure (h : Controls m μ B) : Measure X :=
  Measure.ofMeasurable (fun A _ => mean (fun n => μ n A)) (by simp)
    (fun _ hf hd => h.countablyAdditive hf hd)

theorem Controls.measure_apply (h : Controls m μ B) {A : Set X} (hA : MeasurableSet A) :
    h.measure A = mean (fun n => μ n A) :=
  Measure.ofMeasurable_apply _ hA

theorem Controls.measure_bound (h : Controls m μ B) {A : Set X} (hA : MeasurableSet A) :
    h.measure A ≤ B (m A) :=
  (h.measure_apply hA).trans_le (mean_le (fun n => h.bound n _ hA))

theorem Controls.measure_univ (h : Controls m μ B) (hμ : ∀ n, μ n Set.univ = 1) :
    h.measure Set.univ = 1 := by
  simp only [h.measure_apply MeasurableSet.univ, hμ, mean_const]

end KLP.Endpoint
