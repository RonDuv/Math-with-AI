import KLP.Spectral.Interval

/-! Moving a low frequency estimate through an integral operator. A bound on its
matrix coefficients against a low output vector suffices. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral

private theorem cos_lower (t : ℝ) : 1 - t^2/2 ≤ Real.cos t := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t/2)) 2
  rw [sq_abs, sq_abs] at hs
  conv_rhs => rw [show t = 2 * (t/2) by ring, Real.cos_two_mul_eq_one_sub]
  linarith

namespace Action

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (X : Action ℝ H) (Y : Action ℝ F)

/-- A vector with spectral support in the closed band is Lipschitz along the flow. -/
theorem norm_sub_act_of_low {f : H} {B : ℝ} (hB : 0 ≤ B) (hf : X.Supported (low B) f)
    (s : ℝ) : ‖f - X.act s f‖ ≤ B * |s| * ‖f‖ := by
  have hl : ‖f‖^2 * (1 - (B * |s|)^2/2) ≤ RCLike.re (⟪f, X.act s f⟫ : ℂ) := by
    let b := BoundedContinuousFunction.innerProbChar s
    have hb := b.integrable (X.law f)
    rw [← X.charFun_law, charFun_eq_integral_innerProbChar, ← integral_re hb]
    calc
      _ = ∫ _ξ, (1 - (B * |s|)^2/2) ∂X.law f := by
        rw [integral_const, X.law_mass, smul_eq_mul]
      _ ≤ _ := by
        apply integral_mono_ae (integrable_const _) hb.re
        have hm : ∀ᵐ ξ ∂X.law f, |ξ| ≤ B := hf
        filter_upwards [hm] with ξ hξ
        change _ ≤ (BoundedContinuousFunction.innerProbChar s ξ).re
        rw [BoundedContinuousFunction.innerProbChar_apply, Complex.exp_ofReal_mul_I_re,
          Real.inner_apply]
        apply le_trans _ (cos_lower (ξ*s))
        have hu := pow_le_pow_left₀ (abs_nonneg (ξ*s))
          (show |ξ*s| ≤ B * |s| by rw [abs_mul]; exact
            mul_le_mul_of_nonneg_right hξ (abs_nonneg _)) 2
        rw [sq_abs] at hu
        linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map]
  linarith

/-- Use pointwise test bounds and integrate only the input time. For operators
given by P averages this permits a different output time for each P parameter. -/
theorem norm_proj_low_weak (T : H →L[ℂ] F) (f : H) {A B V ε : ℝ}
    (hA : 0 < A) (hV : 0 < V) (hε : 0 ≤ ε)
    (h : let y := Y.proj (measurable_low B) (T f)
         ∀ v ∈ Set.Ioc 0 V, ‖⟪y,T f⟫ - ⟪y,T (X.act v f)⟫‖ ≤ ‖y‖ * ε) :
    ‖Y.proj (measurable_low B) (T f)‖ ≤
      ‖T‖ * (‖X.proj (measurable_low A) f‖ + 2/(A*V)*‖f‖) + ε := by
  let y := Y.proj (measurable_low B) (T f)
  have hi : Integrable (fun v ↦ X.act v f) (volume.restrict (Set.Ioc 0 V)) :=
    (X.strong f).integrableOn_Ioc
  have hiT := T.integrable_comp hi
  have hi' := hiT.const_inner (𝕜 := ℂ) y
  have hy : RCLike.re (⟪y, T f⟫ : ℂ) = ‖y‖^2 := by
    unfold y
    rw [Y.inner_proj_right, inner_self_eq_norm_sq]
  have hl : V * (‖y‖^2 - ‖y‖ * ε) ≤
      ‖y‖ * (‖T‖ * (V * ‖X.proj (measurable_low A) f‖ + (2/A)*‖f‖)) := by
    calc
      _ = ∫ _v in Set.Ioc 0 V, (‖y‖^2 - ‖y‖*ε) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hV.le, sub_zero, smul_eq_mul]
      _ ≤ ∫ v in Set.Ioc 0 V, RCLike.re (⟪y,T (X.act v f)⟫ : ℂ) := by
        apply integral_mono_ae (integrableOn_const
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hi'.re
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        have hu := (Complex.re_le_norm _).trans (h v hv)
        rw [Complex.sub_re] at hu
        change ⟪y, T f⟫.re = ‖y‖^2 at hy
        change _ ≤ ⟪y,T (X.act v f)⟫.re
        linarith
      _ ≤ _ := by
        rw [integral_re hi', integral_inner hiT, T.integral_comp_comm hi]
        apply (Complex.re_le_norm _).trans
        apply (norm_inner_le_norm _ _).trans
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (X.norm_interval_le f hV.le hA)
          (norm_nonneg _))
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with hz | hp
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_left _ (mul_pos hV hp)
  rw [show 2/(A*V) = (2/A)/V by ring]
  have hc : V*((2/A)/V) = 2/A := mul_div_cancel₀ _ hV.ne'
  linarith [congrArg (fun x : ℝ ↦ x*‖f‖*‖y‖*‖T‖) hc]

/-- A multiplier with a Lipschitz commutator loses at most the width of the
averaging interval times the commutator bound and the output bandwidth. -/
theorem norm_proj_low_commutator (T : H →L[ℂ] F) (f : H) {A B V L : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hV : 0 < V) (hL : 0 ≤ L)
    (h : ∀ v ∈ Set.Ioc 0 V, ‖Y.act v (T f) - T (X.act v f)‖ ≤ L*v) :
    ‖Y.proj (measurable_low B) (T f)‖ ≤
      ‖T‖ * (‖X.proj (measurable_low A) f‖ + 2/(A*V)*‖f‖) + (B*‖T f‖ + L)*V := by
  apply X.norm_proj_low_weak Y T f hA hV (by positivity)
  intro y v hv
  have hy := Y.norm_sub_act_of_low hB (Y.supported_proj (measurable_low B) (T f)) v
  rw [abs_of_pos hv.1] at hy
  let z := Y.act v (T f)
  have he : ‖⟪y,T f⟫ - ⟪y,z⟫‖ ≤ B*v*‖y‖*‖T f‖ := by
    rw [← (Y.act v).inner_map_map y (T f), ← inner_sub_left]
    apply (norm_inner_le_norm _ _).trans
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ ⟪y,z⟫ _).trans
  rw [← inner_sub_right (𝕜 := ℂ) y z (T (X.act v f))]
  calc
    _ ≤ B*v*‖y‖*‖T f‖ + ‖y‖*(L*v) := add_le_add he ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (h v hv) (norm_nonneg _)))
    _ = ‖y‖ * ((B*‖T f‖ + L)*v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv.2 (by positivity))
      (norm_nonneg _)

end Action
end KLP.Spectral
