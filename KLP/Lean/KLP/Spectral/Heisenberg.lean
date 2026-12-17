import KLP.Spectral.Shear

/-! Lipschitz Heisenberg inequality with an explicit error for low input frequencies. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral

/-- Closed low-frequency interval. -/
def low (A : ℝ) : Set ℝ := {t | |t| ≤ A}

theorem measurable_low (A : ℝ) : MeasurableSet (low A) :=
  measurableSet_le continuous_abs.measurable measurable_const

namespace Action

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Action V H)

/-- Exact conjugacy by T of a one-parameter subgroup suffices to transport its marginal. -/
theorem law_line_intertwine (v w : V) (T : H ≃ₗᵢ[ℂ] H)
    (h : ∀ t : ℝ, ∀ f, R.act (t • v) (T f) = T (R.act (t • w) f)) (x : H) :
    (R.line v).law (T x) = (R.law x).map (fun ξ ↦ inner ℝ ξ w) := by
  apply R.law_intertwine (R.line v) (π := fun ξ ↦ inner ℝ ξ w) (by fun_prop) T
  exact fun t ↦ ⟨t • w, fun ξ ↦ by simp [real_inner_smul_right], h t⟩

theorem norm_low_line_sq (v : V) (x : H) (A : ℝ) :
    ‖(R.line v).proj (measurable_low A) x‖ ^ 2 =
      (R.law x).real {ξ | |inner ℝ ξ v| ≤ A} := by
  rw [norm_proj_sq, law_line, measureReal_def, Measure.map_apply (by fun_prop) (measurable_low A)]
  rfl

/-- A Lipschitz version of the shear inequality. The relation on T is exactly
the action identity coming from the commutator [Y,U] = X with X central. -/
theorem heisenberg (X U : V) (T : ℝ → H ≃ₗᵢ[ℂ] H)
    (hcomm : ∀ s t : ℝ, ∀ f, R.act (t • U) (T s f) = T s (R.act (t • (U - s • X)) f))
    (f : H) {A B h L : ℝ} (hA : 0 < A) (hB : 0 < B) (hh : 0 < h)
    (hscale : B ≤ A * h^3) (hL : 0 ≤ L)
    (hlip : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - T t f‖ ≤ L*t) :
    ‖(R.line U).proj (measurable_low B) f‖ ≤
      ‖(R.line X).proj (measurable_low A) f‖ + h * (‖f‖ + 3*L) := by
  let a := fun ξ : V ↦ inner ℝ ξ X
  let b := fun ξ : V ↦ inner ℝ ξ U
  have ha : Measurable a := by unfold a; fun_prop
  have hb : Measurable b := by unfold b; fun_prop
  have hd : B/A ≤ h^3 := (div_le_iff₀ hA).mpr (by rwa [mul_comm])
  refine (R.line U).shear_estimate (measurable_low B) (R.law f) ha hb f
    (fun t ↦ T t f) (div_pos hB hA) hh hd (norm_nonneg _) hL (R.law_mass f).le hlip ?_
  intro s _ _
  rw [R.norm_low_line_sq, R.law_line_intertwine U (U-s • X) (T s) (hcomm s),
    measureReal_def, Measure.map_apply (by fun_prop) (measurable_low B)]
  refine (measureReal_mono (μ := R.law f) ?_).trans
    (measureReal_union_le (sector a b (B / A) s) {ξ | |inner ℝ ξ X| ≤ A})
  intro ξ hξ
  change |inner ℝ ξ (U - s • X)| ≤ B at hξ
  rw [inner_sub_right, real_inner_smul_right] at hξ
  by_cases hsmall : |a ξ| ≤ A
  · exact Or.inr hsmall
  have hlarge : A < |a ξ| := lt_of_not_ge hsmall
  refine Or.inl ⟨abs_pos.mp (hA.trans hlarge), hξ.trans ?_⟩
  calc
    B = B / A * A := (div_mul_cancel₀ B hA.ne').symm
    _ ≤ B / A * |a ξ| := mul_le_mul_of_nonneg_left hlarge.le (div_pos hB hA).le

end Action
end KLP.Spectral
