import KLP.Spectral.Multiplier

/-! Bounds, exact support and a continuous linear operator for the spectral calculus. -/
noncomputable section
open MeasureTheory Filter
open scoped ComplexInnerProductSpace

namespace KLP.Spectral

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {k : V → ℂ}

theorem integrable_sq_symbol (μ : Measure V) [IsFiniteMeasure μ] (hk : Integrable k) :
    Integrable (fun ξ ↦ ‖symbol k ξ‖ ^ 2) μ := by
  have h : MemLp (symbol k) (↑(2 : ℕ)) μ := by simpa using symbol_memLp μ hk
  exact h.integrable_norm_pow' (p := 2)

namespace Action
variable (U : Action V H) {C : ℝ} {s : Set V}

theorem norm_average_le_of_ae (hk : Integrable k) (x : H) (hC : 0 ≤ C)
    (h : ∀ᵐ ξ ∂U.law x, ‖symbol k ξ‖ ≤ C) : ‖U.average k x‖ ≤ C * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_average_sq U hk]
  calc
    _ ≤ ∫ _ξ, C^2 ∂U.law x := by
      apply integral_mono_ae (integrable_sq_symbol _ hk) (integrable_const _)
      filter_upwards [h] with ξ hξ using pow_le_pow_left₀ (norm_nonneg _) hξ 2
    _ = _ := by rw [integral_const, U.law_mass, smul_eq_mul, mul_comm, mul_pow]

theorem norm_average_ge_of_ae (hk : Integrable k) (x : H) (hC : 0 ≤ C)
    (h : ∀ᵐ ξ ∂U.law x, C ≤ ‖symbol k ξ‖) : C * ‖x‖ ≤ ‖U.average k x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_average_sq U hk]
  calc
    _ = ∫ _ξ, C^2 ∂U.law x := by rw [integral_const, U.law_mass, smul_eq_mul, mul_comm, mul_pow]
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) (integrable_sq_symbol _ hk)
      filter_upwards [h] with ξ hξ using pow_le_pow_left₀ hC hξ 2

theorem norm_average_le (hk : Integrable k) (x : H) :
    ‖U.average k x‖ ≤ (∫ t, ‖k t‖) * ‖x‖ :=
  U.norm_average_le_of_ae hk x (integral_nonneg fun _ ↦ norm_nonneg _)
    (ae_of_all _ (norm_symbol_le k))

theorem norm_proj_average_le (hs : MeasurableSet s) (hk : Integrable k) (x : H)
    (hC : 0 ≤ C) (h : ∀ ξ ∈ s, ‖symbol k ξ‖ ≤ C) :
    ‖U.proj hs (U.average k x)‖ ≤ C * ‖U.proj hs x‖ := by
  rw [U.proj_average hs hk]
  apply U.norm_average_le_of_ae hk _ hC
  have hm : ∀ᵐ ξ ∂U.law (U.proj hs x), ξ ∈ s := U.supported_proj hs x
  exact hm.mono h

theorem norm_proj_le_of_symbol (hs : MeasurableSet s) (hk : Integrable k) (x : H)
    (hC : 0 ≤ C) (h : ∀ ξ ∈ s, C ≤ ‖symbol k ξ‖) :
    C * ‖U.proj hs x‖ ≤ ‖U.average k x‖ := by
  apply le_trans _ (U.norm_proj_le hs _)
  rw [U.proj_average hs hk]
  apply U.norm_average_ge_of_ae hk _ hC
  have hm : ∀ᵐ ξ ∂U.law (U.proj hs x), ξ ∈ s := U.supported_proj hs x
  exact hm.mono h

theorem average_eq_self_of_ae (hk : Integrable k) (x : H)
    (h : ∀ᵐ ξ ∂U.law x, symbol k ξ = 1) : U.average k x = x := by
  have he : (symbol_memLp (U.law x) hk).toLp _ = character (U.law x) 0 := by
    apply Lp.ext
    filter_upwards [(symbol_memLp (U.law x) hk).coeFn_toLp, character_ae (U.law x) 0, h]
      with ξ h₁ h₂ h₃
    simp only [h₁, h₂, h₃, inner_zero_right, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
  rw [U.average_eq_cyclic hk, he, U.cyclic_character, U.zero_act]

theorem proj_average_eq_self (hs : MeasurableSet s) (hk : Integrable k) (x : H)
    (h : ∀ ξ ∈ s, symbol k ξ = 1) :
    U.proj hs (U.average k x) = U.proj hs x := by
  rw [U.proj_average hs hk]
  apply U.average_eq_self_of_ae hk
  have hm : ∀ᵐ ξ ∂U.law (U.proj hs x), ξ ∈ s := U.supported_proj hs x
  exact hm.mono h

theorem proj_average_eq_zero (hs : MeasurableSet s) (hk : Integrable k) (x : H)
    (h : ∀ ξ ∈ s, symbol k ξ = 0) :
    U.proj hs (U.average k x) = 0 := by
  have h₀ := U.norm_proj_average_le hs hk x le_rfl (C := 0)
    (fun ξ hξ ↦ by simp [h ξ hξ])
  simpa using h₀

omit [CompleteSpace H] in
theorem average_add (hk : Integrable k) (x y : H) :
    U.average k (x+y) = U.average k x + U.average k y := by
  simp only [average, map_add, smul_add, integral_add (U.integrable_smul_act hk x)
    (U.integrable_smul_act hk y)]

omit [CompleteSpace H] in
theorem average_smul (k : V → ℂ) (a : ℂ) (x : H) :
    U.average k (a • x) = a • U.average k x := by
  simp only [average, map_smul, smul_comm _ a, integral_smul]

/-- Integral operator with norm bounded by the L¹ norm of the convolution kernel. -/
def averageCLM (hk : Integrable k) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := U.average k
      map_add' := U.average_add hk
      map_smul' := U.average_smul k }
    (∫ t, ‖k t‖) (U.norm_average_le hk)

@[simp] theorem averageCLM_apply (hk : Integrable k) (x : H) :
    U.averageCLM hk x = U.average k x := rfl

theorem norm_average_le_of_split (hs : MeasurableSet s) (hk : Integrable k)
    (x : H) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ ξ ∈ s, ‖symbol k ξ‖ ≤ A) (hb : ∀ ξ ∈ sᶜ, ‖symbol k ξ‖ ≤ B) :
    ‖U.average k x‖ ≤ A * ‖U.proj hs x‖ + B * ‖x‖ := by
  calc
    _ = ‖U.proj hs (U.average k x) + U.proj hs.compl (U.average k x)‖ :=
      congrArg norm (U.proj_add_compl hs _).symm
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      (U.norm_proj_average_le hs hk x hA ha)
      ((U.norm_proj_average_le hs.compl hk x hB hb).trans
        (mul_le_mul_of_nonneg_left (U.norm_proj_le hs.compl x) hB)))

end Action
end KLP.Spectral
