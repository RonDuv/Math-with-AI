import KLP.Spectral.Bands

/-! Sharp localization around a nonzero frequency and modulation of the compact
cutoff. Both signs are fixed by the positive-translation convention. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral

def phase (s : ℝ) : ℂ := Complex.exp (s * Complex.I)

@[simp] theorem norm_phase (s : ℝ) : ‖phase s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I s

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp [phase, add_mul, Complex.exp_add]

theorem norm_phase_sub (s t : ℝ) : ‖phase s - phase t‖ ≤ |s-t| := by
  have he : phase s - phase t = (phase (s-t) - 1) * phase t := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_phase, mul_one, phase, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem continuous_phase : Continuous phase :=
  (Complex.continuous_ofReal.mul continuous_const).cexp

def modKernel (K m v : ℝ) : ℂ := cutoff K v * phase (-m*v)

theorem integrable_modKernel {K : ℝ} (hK : 0 < K) (m : ℝ) : Integrable (modKernel K m) := by
  have h := integrable_cutoff hK
  have hp : Continuous (fun v : ℝ ↦ phase (-m*v)) :=
    continuous_phase.comp (continuous_const.mul continuous_id)
  exact h.mono (h.1.mul hp.aestronglyMeasurable)
    (ae_of_all _ fun v ↦ by simp [modKernel])

theorem symbol_modKernel (K m ξ : ℝ) : symbol (modKernel K m) ξ = symbol (cutoff K) (ξ-m) := by
  rw [symbol_apply, symbol_apply]
  apply integral_congr_ae
  filter_upwards with v
  rw [Real.inner_apply, Real.inner_apply]
  change phase (v*ξ) * (cutoff K v * phase (-m*v)) = phase (v*(ξ-m)) * cutoff K v
  rw [mul_comm (cutoff K v), ← mul_assoc, ← phase_add, show v*ξ + -m*v = v*(ξ-m) by ring]

namespace Action
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (X : Action ℝ H)

/-- A narrow-band vector differs from the pure phase of its left endpoint by
at most the bandwidth times the parameter. -/
theorem norm_sub_phase_of_supported (f : H) {a b : ℝ} (hab : a ≤ b)
    (hf : X.Supported (Set.Icc a b) f) (t : ℝ) :
    ‖X.act t f - phase (a*t) • f‖ ≤ (b-a) * |t| * ‖f‖ := by
  let μ := X.law f
  let x := character μ t
  let y := character μ 0
  let z := phase (a*t)
  let C := (b-a) * |t|
  have hC : 0 ≤ C := mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg _)
  have hm : ∀ᵐ ξ ∂μ, ξ ∈ Set.Icc a b := hf
  have hbound : ‖x - z • y‖ ≤ ‖(C:ℂ) • y‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub x (z • y), Lp.coeFn_smul z y, Lp.coeFn_smul (C:ℂ) y,
      character_ae μ t, character_ae μ 0, hm] with ξ h₁ h₂ h₃ h₄ h₅ hξ
    rw [Real.inner_apply] at h₄
    have hx : x ξ = phase (ξ*t) := h₄
    have hy : y ξ = 1 := by simpa [y] using h₅
    rw [h₁, h₃, Pi.sub_apply, h₂, Pi.smul_apply, Pi.smul_apply, hy, hx,
      smul_eq_mul, mul_one, smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hC]
    apply (norm_phase_sub _ _).trans
    rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hξ.1)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub hξ.2 le_rfl) (abs_nonneg _)
  rw [← (X.cyclic f).norm_map (x-z • y), ← (X.cyclic f).norm_map ((C:ℂ) • y),
    map_sub, map_smul, map_smul] at hbound
  have hx : X.cyclic f x = X.act t f := X.cyclic_character _ _
  have hy : X.cyclic f y = f := (X.cyclic_character f 0).trans (X.zero_act f)
  rw [hx, hy, norm_smul (C:ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] at hbound
  exact hbound

theorem supported_compl_of_proj_zero {s : Set ℝ} (hs : MeasurableSet s) {f : H}
    (hf : X.proj hs f = 0) : X.Supported sᶜ f := by
  have he := X.proj_add_compl hs f
  rw [hf, zero_add] at he
  simpa only [he] using X.supported_proj hs.compl f

theorem average_modKernel_zero {K A m : ℝ} (hK : 0 < K) (hsep : 2*K + |m| ≤ A)
    (f : H) (hf : X.proj (measurable_low A) f = 0) :
    X.average (modKernel K m) f = 0 := by
  have hs : ∀ᵐ ξ ∂X.law f, ¬ |ξ| ≤ A := X.supported_compl_of_proj_zero _ hf
  have he : ‖X.average (modKernel K m) f‖ ≤ 0 * ‖f‖ := by
    apply X.norm_average_le_of_ae (integrable_modKernel hK m) f le_rfl
    filter_upwards [hs] with ξ hξ
    have hh : 2*K ≤ |ξ-m| := by
      have ht : |ξ| ≤ |ξ-m| + |m| := by simpa only [sub_add_cancel, Real.norm_eq_abs] using norm_add_le (ξ-m) m
      linarith [lt_of_not_ge hξ]
    rw [symbol_modKernel, symbol_cutoff_zero hK hh, norm_zero]
  simpa using he

end Action
end KLP.Spectral
