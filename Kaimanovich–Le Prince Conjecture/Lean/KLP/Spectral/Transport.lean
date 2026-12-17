import KLP.Spectral.Projection

/-! Transport of joint spectral measures and projections by exact intertwining laws. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ENNReal NNReal

namespace KLP.Spectral.Action

section Continuity

variable {V H : Type*} [AddCommGroup V] [TopologicalSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : Action V H)

theorem continuous_act : Continuous (fun p : V × H ↦ U.act p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  have ha : Tendsto (fun q : V × H ↦ U.act q.1 p.2) (𝓝 p) (𝓝 (U.act p.1 p.2)) :=
    ((U.strong p.2).comp continuous_fst).continuousAt
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h₁ : Tendsto (fun q : V × H ↦ dist q.2 p.2) (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp continuous_snd.continuousAt
  have h₂ := h₁.add (tendsto_iff_dist_tendsto_zero.mp ha)
  rw [add_zero] at h₂
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ ?_) h₂
  simpa only [(U.act q.1).isometry.dist_eq] using
    dist_triangle (U.act q.1 q.2) (U.act q.1 p.2) (U.act p.1 p.2)

end Continuity

variable {V H W F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (U : Action V H) (R : Action W F)

/-- A dual parameter change sends the scalar law to the pushforward law. -/
theorem law_transport {π : V → W} (hπ : Measurable π) (x : H) (y : F)
    (h : ∀ t : W, ∃ s : V, (∀ ξ, inner ℝ (π ξ) t = inner ℝ ξ s) ∧
      ⟪y, R.act t y⟫ = ⟪x, U.act s x⟫) :
    R.law y = (U.law x).map π := by
  apply R.law_unique
  intro t
  obtain ⟨s, hs, he⟩ := h t
  rw [he, ← U.charFun_law, charFun_apply, integral_map hπ.aemeasurable (by fun_prop),
    charFun_apply]
  simp only [hs]

theorem supported_transport {π : V → W} (hπ : Measurable π) {S : Set W}
    (hS : MeasurableSet S) (x : H) (y : F) (hl : R.law y = (U.law x).map π) :
    R.Supported S y ↔ U.Supported (π ⁻¹' S) x := by
  unfold Supported
  rw [hl, Measure.map_apply hπ hS.compl]
  rfl

theorem proj_transport {π : V → W} (hπ : Measurable π) (T : H → F)
    (hadd : ∀ x y, T (x+y) = T x + T y)
    (hl : ∀ x, R.law (T x) = (U.law x).map π)
    {S : Set W} (hS : MeasurableSet S) (x : H) :
    R.proj hS (T x) = T (U.proj (hS.preimage hπ) x) := by
  apply R.proj_unique hS (z := T (U.proj (hS.preimage hπ).compl x))
  · rw [← hadd, proj_add_compl]
  · exact (U.supported_transport R hπ hS _ _ (hl _)).mpr (U.supported_proj _ _)
  · exact (U.supported_transport R hπ hS.compl _ _ (hl _)).mpr (U.supported_proj _ _)

/-- For conjugation by a unitary operator T, the relevant dual change is that of
the parameter in T⁻¹ R(t) T. -/
theorem law_intertwine {π : V → W} (hπ : Measurable π) (T : H ≃ₗᵢ[ℂ] F)
    (h : ∀ t : W, ∃ s : V, (∀ ξ, inner ℝ (π ξ) t = inner ℝ ξ s) ∧
      ∀ x, R.act t (T x) = T (U.act s x)) (x : H) :
    R.law (T x) = (U.law x).map π := by
  apply U.law_transport R hπ x (T x)
  intro t
  obtain ⟨s, hs, ht⟩ := h t
  exact ⟨s, hs, by rw [ht, LinearIsometryEquiv.inner_map_map]⟩

theorem proj_intertwine {π : V → W} (hπ : Measurable π) (T : H ≃ₗᵢ[ℂ] F)
    (h : ∀ t : W, ∃ s : V, (∀ ξ, inner ℝ (π ξ) t = inner ℝ ξ s) ∧
      ∀ x, R.act t (T x) = T (U.act s x))
    {S : Set W} (hS : MeasurableSet S) (x : H) :
    R.proj hS (T x) = T (U.proj (hS.preimage hπ) x) :=
  U.proj_transport R hπ T (map_add T) (U.law_intertwine R hπ T h) hS x

/-- Restrict the action to an arbitrary additive line. -/
def line (v : V) : Action ℝ H where
  act t := U.act (t • v)
  zero_act x := by rw [zero_smul, U.zero_act]
  add_act s t x := by rw [add_smul, U.add_act]
  strong x := (U.strong x).comp (continuous_id.smul continuous_const)

theorem law_line (v : V) (x : H) :
    (U.line v).law x = (U.law x).map (fun ξ ↦ inner ℝ ξ v) := by
  refine U.law_transport (U.line v) (π := fun ξ ↦ inner ℝ ξ v) (by fun_prop) x x
    (fun t ↦ ⟨t • v, ?_, rfl⟩)
  intro ξ
  simp [real_inner_smul_right]

theorem proj_line (v : V) {S : Set ℝ} (hS : MeasurableSet S) (x : H) :
    (U.line v).proj hS x = U.proj (hS.preimage
      (show Measurable (fun ξ : V ↦ inner ℝ ξ v) by fun_prop)) x :=
  U.proj_transport (U.line v) (π := fun ξ ↦ inner ℝ ξ v) (by fun_prop) id
    (fun _ _ ↦ rfl) (U.law_line v) hS x

end KLP.Spectral.Action
