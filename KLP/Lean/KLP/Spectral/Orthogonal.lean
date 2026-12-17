import KLP.Spectral.Projection

/-! Orthogonality, the projection product rule, and Parseval for countable partitions. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ENNReal NNReal Function

namespace KLP.Spectral.Action

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {s t : Set V} {x y : H} {U : Action V H}

theorem Supported.inter (hs : U.Supported s x) (ht : U.Supported t x) :
    U.Supported (s ∩ t) x := by
  unfold Supported at *
  rw [Set.compl_inter]
  exact measure_union_null hs ht

theorem Supported.proj (hx : U.Supported s x) (ht : MeasurableSet t) :
    U.Supported s (U.proj ht x) := by
  unfold Supported at *
  rw [law_proj]
  exact le_bot_iff.mp ((Measure.restrict_le_self (μ := U.law x) (s := t) sᶜ).trans hx.le)

variable (U)

theorem proj_proj (hs : MeasurableSet s) (ht : MeasurableSet t) (x : H) :
    U.proj hs (U.proj ht x) = U.proj (hs.inter ht) x := by
  symm
  apply U.proj_unique (hs.inter ht) (z := U.proj hs.compl (U.proj ht x) + U.proj ht.compl x)
  · rw [← add_assoc, U.proj_add_compl hs, U.proj_add_compl ht]
  · exact (U.supported_proj hs _).inter ((U.supported_proj ht x).proj hs)
  · exact ((U.supported_proj hs.compl _).mono
      (Set.compl_subset_compl.mpr Set.inter_subset_left)).add
      ((U.supported_proj ht.compl x).mono
        (Set.compl_subset_compl.mpr Set.inter_subset_right))

@[simp] theorem proj_idempotent (hs : MeasurableSet s) (x : H) :
    U.proj hs (U.proj hs x) = U.proj hs x :=
  U.proj_eq_self hs (U.supported_proj hs x)

theorem inner_proj_compl (hs : MeasurableSet s) (x : H) :
    ⟪U.proj hs x, U.proj hs.compl x⟫ = 0 := by
  rw [proj_apply, proj_apply, part, part, LinearIsometry.inner_map_map, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [mask_ae (U.law x) hs, mask_ae (U.law x) hs.compl] with ξ h₁ h₂
  rw [h₁, h₂]
  by_cases hξ : ξ ∈ s <;> simp [hξ]

theorem inner_supported_compl (hs : MeasurableSet s)
    (hx : U.Supported s x) (hy : U.Supported sᶜ y) : ⟪x, y⟫ = 0 := by
  have he := U.proj_unique (x := x+y) hs rfl hx hy
  have he' : U.proj hs.compl (x+y) = y := by
    have h := U.proj_add_compl hs (x+y)
    rw [he] at h
    exact add_left_cancel h
  simpa only [he, he'] using U.inner_proj_compl hs (x+y)

theorem inner_proj_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) (x y : H) : ⟪U.proj hs x, U.proj ht y⟫ = 0 :=
  U.inner_supported_compl hs (U.supported_proj hs x)
    ((U.supported_proj ht y).mono (fun _ hz hs' ↦ Set.disjoint_left.mp hd hs' hz))

theorem inner_proj_right (hs : MeasurableSet s) (x y : H) :
    ⟪U.proj hs x, y⟫ = ⟪U.proj hs x, U.proj hs y⟫ := by
  have h := inner_add_right (𝕜 := ℂ) (U.proj hs x) (U.proj hs y) (U.proj hs.compl y)
  rw [proj_add_compl, U.inner_proj_disjoint hs hs.compl disjoint_compl_right, add_zero] at h
  exact h

theorem proj_symmetric (hs : MeasurableSet s) (x y : H) :
    ⟪U.proj hs x, y⟫ = ⟪x, U.proj hs y⟫ := by
  rw [U.inner_proj_right, ← inner_conj_symm x (U.proj hs y), U.inner_proj_right hs y x,
    inner_conj_symm]

/-- The projected norms are an exact square partition, including atoms on boundaries. -/
theorem hasSum_norm_proj_sq {ι : Type*} [Countable ι] {A : ι → Set V}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    (hc : ⋃ i, A i = Set.univ) (x : H) :
    HasSum (fun i ↦ ‖U.proj (hA i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have hi : ∑' i, U.law x (A i) = U.law x Set.univ := by
    rw [← measure_iUnion hd hA, hc]
  have h := ENNReal.hasSum_toReal (hi ▸ measure_ne_top (U.law x) Set.univ :
    ∑' i, U.law x (A i) ≠ ∞)
  rw [← ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top (U.law x) (A i)), hi] at h
  simp only [norm_proj_sq, ← U.law_mass x, measureReal_def]
  exact h

end KLP.Spectral.Action
