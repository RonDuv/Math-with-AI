import KLP.Spectral.Shear

/-! Mixing by separating cones with unipotents. Only one positive-root Lipschitz
bound is needed for the opposite-root coefficient estimate. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def cone (a b : V → ℝ) (d : ℝ) : Set V := {ξ | |b ξ| ≤ d * |a ξ|}

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem measurableSet_cone {a b : V → ℝ} (ha : Measurable a) (hb : Measurable b) (d : ℝ) :
    MeasurableSet (cone a b d) := by
  unfold cone
  exact measurableSet_le (by fun_prop) (by fun_prop)

namespace Action
variable (R : Action V H) {a b : V → ℝ}

/-- A shear in the joint frequency coordinates. This follows from dual covariance
whenever the given unipotents normalize the commuting family. -/
def Shears (a b : V → ℝ) (T : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ t : ℝ, ∃ π : V → V, Measurable π ∧ (∀ ξ, a (π ξ) = a ξ) ∧
    (∀ ξ, b (π ξ) = b ξ - t * a ξ) ∧ ∀ f, R.law (T t f) = (R.law f).map π

theorem norm_proj_cone (ha : Measurable a) (hb : Measurable b)
    {T : ℝ → H ≃ₗᵢ[ℂ] H} (hT : R.Shears a b T) (f : H)
    (hzero : R.law f {ξ | a ξ = 0 ∧ b ξ = 0} = 0)
    {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hLip : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - T t f‖ ≤ L*t) :
    ‖R.proj (measurableSet_cone ha hb (h^3)) f‖ ≤ h * (‖f‖ + 3*L) := by
  have hs := measurableSet_cone ha hb (h^3)
  rw [← zero_add (h * _)]
  refine R.shear_estimate hs (R.law f) ha hb f (fun t ↦ T t f)
    (pow_pos hh 3) hh le_rfl le_rfl hL (R.law_mass f).le hLip ?_
  intro t _ _
  obtain ⟨π, hπ, haπ, hbπ, hπf⟩ := hT t
  let E := {ξ | a ξ = 0 ∧ b ξ = 0}
  have hE : (R.law f).real E = 0 := by
    rw [measureReal_def, show (R.law f) E = 0 from hzero, ENNReal.toReal_zero]
  rw [hπf, measureReal_def, Measure.map_apply hπ hs, zero_pow (by decide : 2 ≠ 0)]
  refine (measureReal_mono (μ := R.law f) ?_).trans
    ((measureReal_union_le (sector a b (h^3) t) E).trans (by rw [hE]))
  intro ξ hξ
  change |b (π ξ)| ≤ h^3 * |a (π ξ)| at hξ
  rw [haπ, hbπ] at hξ
  by_cases hax : a ξ = 0
  · exact Or.inr ⟨hax, by simpa [hax] using hξ⟩
  exact Or.inl ⟨hax, hξ⟩

theorem inner_le_of_transport {C D : Set V} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (S : H ≃ₗᵢ[ℂ] H) {π : V → V} (hπ : Measurable π)
    (hm : ∀ f, R.law (S f) = (R.law f).map π) (hcd : Cᶜ ⊆ π ⁻¹' D)
    (f g : H) :
    ‖⟪S f, g⟫‖ ≤ ‖R.proj hC f‖ * ‖g‖ + ‖f‖ * ‖R.proj hD g‖ := by
  have hs : R.Supported D (S (R.proj hC.compl f)) :=
    (R.supported_transport R hπ hD _ _ (hm _)).mpr ((R.supported_proj hC.compl f).mono hcd)
  have he := R.inner_proj_right hD (S (R.proj hC.compl f)) g
  rw [R.proj_eq_self hD hs] at he
  calc
    _ = ‖⟪S (R.proj hC f), g⟫ + ⟪S (R.proj hC.compl f), g⟫‖ := by
      rw [← inner_add_left, ← map_add, proj_add_compl]
    _ ≤ ‖⟪S (R.proj hC f), g⟫‖ + ‖⟪S (R.proj hC.compl f), g⟫‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [he]
      apply add_le_add
      · simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ)
          (S (R.proj hC f)) g
      · apply (norm_inner_le_norm _ _).trans
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right (R.norm_proj_le hC.compl f) (norm_nonneg _)

/-- A shear and its opposite suffice. Both input and output are tested on the same cone. -/
theorem unipotent_mixing (ha : Measurable a) (hb : Measurable b)
    {T S : ℝ → H ≃ₗᵢ[ℂ] H} (hT : R.Shears a b T) (hS : R.Shears b a S)
    (f g : H) (hf : R.law f {ξ | a ξ = 0 ∧ b ξ = 0} = 0)
    (hg : R.law g {ξ | a ξ = 0 ∧ b ξ = 0} = 0)
    {h L M s : ℝ} (hh : 0 < h) (hs : 2 ≤ |s| * h^3) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLf : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - T t f‖ ≤ L*t)
    (hMg : ∀ t, 0 ≤ t → t ≤ 3*h → ‖g - T t g‖ ≤ M*t) :
    ‖⟪S s f, g⟫‖ ≤ h * (‖f‖ + 3*L) * ‖g‖ + ‖f‖ * (h * (‖g‖ + 3*M)) := by
  obtain ⟨π, hπ, hbπ, haπ, hm⟩ := hS s
  have hcone := measurableSet_cone ha hb (h^3)
  apply (R.inner_le_of_transport hcone hcone (S s) hπ hm ?_ f g).trans
  · exact add_le_add (mul_le_mul_of_nonneg_right (R.norm_proj_cone ha hb hT f hf hh hL hLf)
      (norm_nonneg _)) (mul_le_mul_of_nonneg_left (R.norm_proj_cone ha hb hT g hg hh hM hMg)
      (norm_nonneg _))
  intro ξ hξ
  change ¬ |b ξ| ≤ h^3 * |a ξ| at hξ
  change |b (π ξ)| ≤ h^3 * |a (π ξ)|
  rw [hbπ, haπ]
  have hab : |s| * |b ξ| ≤ |a ξ| + |a ξ - s * b ξ| := by
    simpa only [sub_sub_cancel, abs_mul] using abs_sub (a ξ) (a ξ - s*b ξ)
  have h₁ := mul_le_mul_of_nonneg_left hab (pow_pos hh 3).le
  have h₂ := mul_le_mul_of_nonneg_right hs (abs_nonneg (b ξ))
  nlinarith [lt_of_not_ge hξ]

/-- A diagonal sends the complement of the first cone into the opposite cone. -/
theorem diagonal_mixing (ha : Measurable a) (hb : Measurable b)
    {T S : ℝ → H ≃ₗᵢ[ℂ] H} (hT : R.Shears a b T) (hS : R.Shears b a S)
    (D : H ≃ₗᵢ[ℂ] H) {π : V → V} (hπ : Measurable π)
    (hm : ∀ f, R.law (D f) = (R.law f).map π)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (haπ : ∀ ξ, a (π ξ) = c * a ξ) (hbπ : ∀ ξ, b (π ξ) = d * b ξ)
    (f g : H) (hf : R.law f {ξ | a ξ = 0 ∧ b ξ = 0} = 0)
    (hg : R.law g {ξ | b ξ = 0 ∧ a ξ = 0} = 0)
    {h L M : ℝ} (hh : 0 < h) (hratio : c ≤ h^6 * d) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLf : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - T t f‖ ≤ L*t)
    (hMg : ∀ t, 0 ≤ t → t ≤ 3*h → ‖g - S t g‖ ≤ M*t) :
    ‖⟪D f, g⟫‖ ≤ h * (‖f‖ + 3*L) * ‖g‖ + ‖f‖ * (h * (‖g‖ + 3*M)) := by
  apply (R.inner_le_of_transport (measurableSet_cone ha hb (h^3))
    (measurableSet_cone hb ha (h^3)) D hπ hm ?_ f g).trans
  · exact add_le_add (mul_le_mul_of_nonneg_right (R.norm_proj_cone ha hb hT f hf hh hL hLf)
      (norm_nonneg _)) (mul_le_mul_of_nonneg_left (R.norm_proj_cone hb ha hS g hg hh hM hMg)
      (norm_nonneg _))
  intro ξ hξ
  change ¬ |b ξ| ≤ h^3 * |a ξ| at hξ
  change |a (π ξ)| ≤ h^3 * |b (π ξ)|
  rw [haπ, hbπ, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
  calc
    c * |a ξ| ≤ h^6*d*|a ξ| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
    _ = h^3 * (d * (h^3 * |a ξ|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (lt_of_not_ge hξ).le hd) (pow_pos hh 3).le

end Action
end KLP.Spectral
