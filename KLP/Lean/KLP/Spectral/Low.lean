import KLP.Spectral.Heisenberg
import KLP.Spectral.Mixing

/-! A low frequency estimate from one positive-root Lipschitz bound. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral

theorem half_le_cos {t : ℝ} (ht : |t| ≤ 1) : 1/2 ≤ Real.cos t := by
  have hs := Real.abs_sin_le_abs (x := t/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
  have hu : |Real.sin (t/2)| ≤ 1/2 := hs.trans (by linarith)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hsq
  rw [show t = 2 * (t/2) by ring, Real.cos_two_mul_eq_one_sub]
  linarith

namespace Action
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (X : Action ℝ H)

theorem inner_proj_low_lower (f : H) {τ s : ℝ} (hs : |s| * τ ≤ 1) :
    ‖X.proj (measurable_low τ) f‖^2 * (1/2) ≤
      ⟪X.proj (measurable_low τ) f, X.act s f⟫.re := by
  let y := X.proj (measurable_low τ) f
  rw [X.inner_proj_right, X.proj_act, ← X.charFun_law, charFun_eq_integral_innerProbChar]
  let b := BoundedContinuousFunction.innerProbChar s
  change ‖y‖^2 * (1/2) ≤ RCLike.re (∫ ξ, b ξ ∂X.law y)
  have hb := b.integrable (X.law y)
  rw [← integral_re hb]
  have hm : ∀ᵐ ξ ∂X.law y, |ξ| ≤ τ := X.supported_proj (measurable_low τ) f
  calc
    _ = ∫ _ξ, (1/2 : ℝ) ∂X.law y := by rw [integral_const, X.law_mass, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) hb.re
      filter_upwards [hm] with ξ hξ
      change (1:ℝ)/2 ≤ (BoundedContinuousFunction.innerProbChar s ξ).re
      rw [BoundedContinuousFunction.innerProbChar_apply, Complex.exp_ofReal_mul_I_re, Real.inner_apply]
      apply half_le_cos
      rw [abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left hξ (abs_nonneg _)).trans hs

private theorem lag_ge {S : ℝ} (hS : 0 ≤ S) {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    S ≤ |(i.val : ℝ)*S - j.val*S| := by
  rw [← sub_mul, abs_mul, abs_of_nonneg hS]
  apply le_mul_of_one_le_left hS
  rcases lt_or_gt_of_ne hij with h | h
  · have h₁ : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val < j.val from h)
    linarith [neg_le_abs ((i.val : ℝ) - j.val)]
  · have h₁ : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val < i.val from h)
    linarith [le_abs_self ((i.val : ℝ) - j.val)]

omit [CompleteSpace H] in
private theorem norm_grid_upper (f : H) (N : ℕ) {S A : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hmix : ∀ s, S ≤ |s| → ‖⟪X.act s f, f⟫‖ ≤ A) :
    ‖∑ i : Fin N, X.act ((i.val:ℝ)*S) f‖ ^ 2 ≤
      (N:ℝ)*‖f‖^2 + (N:ℝ)^2*A := by
  let v := fun i : Fin N ↦ X.act ((i.val:ℝ)*S) f
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N, ⟪v i, v j⟫.re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      change ⟪∑ i, v i, ∑ i, v i⟫.re = _
      rw [sum_inner]
      simp only [inner_sum, Complex.re_sum]
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ((if i = j then ‖f‖^2 else 0) + A) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl]
        change RCLike.re (⟪v i, v i⟫ : ℂ) ≤ _
        rw [inner_self_eq_norm_sq]
        simpa only [v, LinearIsometryEquiv.norm_map] using le_add_of_nonneg_right
          (a := ‖f‖^2) hA
      rw [ite_eq_right h, zero_add]
      apply (Complex.re_le_norm _).trans
      let s := (i.val:ℝ)*S - j.val*S
      have he : ⟪v i, v j⟫ = ⟪X.act s f, f⟫ := by
        rw [← (X.act ((j.val:ℝ)*S)).inner_map_map (X.act s f) f, ← X.add_act]
        simp only [s, add_sub_cancel, v]
      rw [he]
      exact hmix s (lag_ge hS h)
    _ = _ := by simp [Finset.sum_add_distrib]; ring

/-- An unnormalized grid average keeps at least half the amplitude of the low band.
The mixing hypothesis only needs lags outside a fixed interval. -/
theorem norm_proj_low_sq_le (f : H) (N : ℕ) {τ S A : ℝ} (hτ : 0 ≤ τ)
    (hS : 0 ≤ S) (hA : 0 ≤ A) (hscale : ((N:ℝ)-1)*S*τ ≤ 1)
    (hmix : ∀ s, S ≤ |s| → ‖⟪X.act s f, f⟫‖ ≤ A) :
    (N:ℝ)^2 * ‖X.proj (measurable_low τ) f‖^2 ≤
      4 * ((N:ℝ)*‖f‖^2 + (N:ℝ)^2*A) := by
  let v := fun i : Fin N ↦ X.act ((i.val:ℝ)*S) f
  let y := X.proj (measurable_low τ) f
  have hl : (N:ℝ)*‖y‖^2*(1/2) ≤ ‖y‖ * ‖∑ i, v i‖ := by
    calc
      _ = ∑ _i : Fin N, ‖y‖^2 * (1/2) := by simp [mul_assoc]
      _ ≤ ∑ i : Fin N, ⟪y, v i⟫.re := by
        apply Finset.sum_le_sum
        intro i _
        apply X.inner_proj_low_lower
        rw [abs_of_nonneg (by positivity : 0 ≤ (i.val:ℝ)*S)]
        have hi : (i.val:ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hS) hτ).trans
          hscale
      _ ≤ _ := by
        rw [← Complex.re_sum, ← inner_sum]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hb : (N:ℝ) * ‖y‖ ≤ 2 * ‖∑ i, v i‖ := by
    rcases (norm_nonneg y).eq_or_lt with he | hp
    · rw [← he, mul_zero]; positivity
    exact (mul_le_mul_iff_right₀ hp).mp (by linarith)
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)*‖y‖) hb 2
  rw [mul_pow, mul_pow] at hs
  norm_num at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (X.norm_grid_upper f N hS hA hmix) (by norm_num))


/-- Quantitative low-frequency consequence of the cone estimate. For τ of size q⁸
the low part has norm bounded by a constant times q. -/
theorem norm_proj_low_of_shear
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (R : Action V H) {a b : V → ℝ}
    (ha : Measurable a) (hb : Measurable b) {T : ℝ → H ≃ₗᵢ[ℂ] H}
    (hT : R.Shears a b T) (hX : R.Shears b a X.act)
    (f : H) (hf : R.law f {ξ | a ξ = 0 ∧ b ξ = 0} = 0)
    {q L τ : ℝ} (hq : 0 < q) (hτ : 0 ≤ τ) (hscale : 2*τ ≤ q^8) (hL : 0 ≤ L)
    (hlip : ∀ t, 0 ≤ t → t ≤ 3*q^2 → ‖f - T t f‖ ≤ L*t) :
    ‖X.proj (measurable_low τ) f‖ ≤ 4*q*(‖f‖ + 3*L) := by
  let M := ‖f‖ + 3*L
  have hM : 0 ≤ M := by unfold M; positivity
  have hfM : ‖f‖ ≤ M := by unfold M; linarith
  obtain ⟨N, hn, hN, hN'⟩ := exists_grid hq
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast hn
  let S := 2 / q^6
  have hS : 0 < S := by unfold S; positivity
  have hsτ : S * τ ≤ q^2 := by
    unfold S
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < q^6)]
    convert hscale using 1
    ring
  have hgrid : ((N:ℝ)-1)*S*τ ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsτ (sub_nonneg.mpr hn₁)).trans hN'
  have hmix : ∀ s : ℝ, S ≤ |s| → ‖⟪X.act s f, f⟫‖ ≤ 2*q^2*M^2 := by
    intro s hs
    have hlag : 2 ≤ |s| * (q^2)^3 := by
      rw [← pow_mul]
      exact (div_le_iff₀ (by positivity : 0 < q^6)).mp hs
    apply (R.unipotent_mixing ha hb hT hX f f hf hf (pow_pos hq 2)
      hlag hL hL hlip hlip).trans
    change q^2*M*‖f‖ + ‖f‖*(q^2*M) ≤ _
    calc
      _ ≤ q^2*M*M + M*(q^2*M) := by gcongr
      _ = _ := by ring
  have hbound := X.norm_proj_low_sq_le f N hτ hS.le (by positivity) hgrid hmix
  have haux : (N:ℝ)*‖f‖^2 ≤ (N:ℝ)^2*q^2*M^2 := by
    calc
      _ ≤ (N:ℝ)*M^2 := by gcongr
      _ ≤ (N:ℝ)*M^2*((N:ℝ)*q^2) := le_mul_of_one_le_right (by positivity) hN
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^2)
  apply hbound.trans
  change _ ≤ (N:ℝ)^2 * (4*q*M)^2
  nlinarith [show 0 ≤ (N:ℝ)^2*q^2*M^2 by positivity]

end Action
end KLP.Spectral

