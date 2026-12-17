import KLP.Spectral.Oscillation

/-! Exact cancellation with a linearly varying output time. The joint shear
need not differentiate the input vector. -/
noncomputable section
open MeasureTheory

namespace KLP.Spectral

/-- A finite measure with a quadratic interval bound is zero there.
The midpoint may be counted twice, so atoms require no assumption. -/
theorem measure_interval_zero (μ : Measure ℝ) [IsFiniteMeasure μ] {x y C : ℝ} (hxy : x ≤ y)
    (h : ∀ a b, x ≤ a → a ≤ b → b ≤ y → μ.real (Set.Icc a b) ≤ C*(b-a)^2) :
    μ.real (Set.Icc x y) = 0 := by
  have aux (n : ℕ) : ∀ a b, x ≤ a → a ≤ b → b ≤ y →
      ((n:ℝ)+1)*μ.real (Set.Icc a b) ≤ C*(b-a)^2 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro a b ha hab hb
      let m := (a+b)/2
      have ham : a ≤ m := by unfold m; linarith
      have hmb : m ≤ b := by unfold m; linarith
      have h₁ := ih a m ha ham (hmb.trans hb)
      have h₂ := ih m b (ha.trans ham) hmb hb
      have h₃ : μ.real (Set.Icc a b) ≤ μ.real (Set.Icc a m) + μ.real (Set.Icc m b) :=
        (measureReal_mono Set.Icc_subset_Icc_union_Icc).trans (measureReal_union_le _ _)
      calc
        _ ≤ (2*((n:ℝ)+1)) * (μ.real (Set.Icc a m) + μ.real (Set.Icc m b)) :=
          mul_le_mul (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) h₃
            measureReal_nonneg (by positivity)
        _ = 2 * (((n:ℝ)+1)*μ.real (Set.Icc a m) + ((n:ℝ)+1)*μ.real (Set.Icc m b)) := by ring
        _ ≤ 2 * (C*(m-a)^2 + C*(b-m)^2) := by gcongr
        _ = _ := by unfold m; ring
  by_contra hn
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨n,hn'⟩ := exists_nat_gt (C*(y-x)^2 / μ.real (Set.Icc x y))
  have hlt := (div_lt_iff₀ hp).mp hn'
  linarith [aux n x y le_rfl hxy le_rfl]

namespace Action
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (X : Action ℝ H) (Y : Action ℝ F)

/-- Linear transport at speed c, averaged at input bandwidth K. -/
def linearPart (K c : ℝ) (T : H →L[ℂ] F) (f : H) : F :=
  ∫ v : ℝ, cutoff K v • Y.act (-c*v) (T (X.act v f))

omit [CompleteSpace H] [CompleteSpace F] in
theorem integrable_linearPart {K : ℝ} (hK : 0 < K) (c : ℝ) (T : H →L[ℂ] F) (f : H) :
    Integrable (fun v : ℝ ↦ cutoff K v • Y.act (-c*v) (T (X.act v f))) := by
  have hc : Continuous (fun v : ℝ ↦ Y.act (-c*v) (T (X.act v f))) :=
    Y.continuous_act.comp ((continuous_const.mul continuous_id).prodMk
      (T.continuous.comp (X.strong f)))
  have hk := integrable_cutoff hK
  apply (hk.norm.mul_const (‖T‖ * ‖f‖)).mono' (hk.1.fun_smul hc.aestronglyMeasurable)
  filter_upwards with v
  rw [norm_smul, LinearIsometryEquiv.norm_map]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm (X.act v f)


private theorem norm_proj_Icc_linearPart {K A c a b : ℝ} (hK : 0 < K) (hab : a ≤ b)
    (hsep : 2*K + |c*a| ≤ A) (T : H →L[ℂ] F) (f : H)
    (hf : X.proj (measurable_low A) f = 0) :
    ‖Y.proj (measurableSet_Icc (a := a) (b := b)) (X.linearPart Y K c T f)‖ ≤
      ((b-a)*|c| * (‖T‖*‖f‖)) * (firstMoment/K) := by
  let P := Y.proj (measurableSet_Icc (a := a) (b := b))
  let S := P.comp T
  let k := modKernel K (c*a)
  have hk : Integrable k := integrable_modKernel hK _
  have hz : (∫ v, S (k v • X.act v f)) = 0 := by
    rw [S.integral_comp_comm (X.integrable_smul_act hk f)]
    change S (X.average (modKernel K (c*a)) f) = 0
    rw [X.average_modKernel_zero hK hsep f hf, map_zero]
  let g := fun v : ℝ ↦ cutoff K v • Y.act (-c*v) (T (X.act v f))
  have hg : Integrable g := X.integrable_linearPart Y hK c T f
  change ‖P (∫ v, g v)‖ ≤ _
  rw [← P.integral_comp_comm hg]
  conv_lhs => arg 1; rw [← sub_zero (∫ v, P (g v)), ← hz]
  rw [← integral_sub (P.integrable_comp hg) (S.integrable_comp (X.integrable_smul_act hk f)),
    ← cutoff_moment hK, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((cutoff_moment_integrable hK).const_mul _)
  filter_upwards with v
  let w := T (X.act v f)
  have hw : ‖P w‖ ≤ ‖T‖*‖f‖ := (Y.norm_proj_le _ _).trans <| by
    simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm (X.act v f)
  have hloc : ‖Y.act (-c*v) (P w) - phase (a*(-c*v)) • P w‖ ≤
      (b-a) * |-c*v| * (‖T‖ * ‖f‖) :=
    (Y.norm_sub_phase_of_supported _ hab (Y.supported_proj _ w) _).trans
      (mul_le_mul_of_nonneg_left hw (mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg _)))
  have he : P (g v) - S (k v • X.act v f) =
      cutoff K v • (Y.act (-c*v) (P w) - phase (a*(-c*v)) • P w) := by
    change P (cutoff K v • Y.act (-c*v) w) - S (k v • X.act v f) = _
    rw [map_smul, map_smul, smul_sub]
    change cutoff K v • Y.proj measurableSet_Icc (Y.act (-c*v) w) -
      (cutoff K v * phase (-(c*a)*v)) • P w = _
    rw [Y.proj_act, mul_smul, show -(c*a)*v = a*(-c*v) by ring]
  rw [he, norm_smul]
  apply (mul_le_mul_of_nonneg_left hloc (norm_nonneg _)).trans
  rw [abs_mul, abs_neg]
  exact le_of_eq (by ring)

/-- Exact cancellation. A linear drift of speed c may move the output as long
as the broadened output band remains inside the input gap. -/
theorem proj_linearPart_zero {K A B c : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hsep : 2*K + |c| *B ≤ A) (T : H →L[ℂ] F) (f : H)
    (hf : X.proj (measurable_low A) f = 0) :
    Y.proj (measurable_low B) (X.linearPart Y K c T f) = 0 := by
  let z := X.linearPart Y K c T f
  have hz : (Y.law z).real (Set.Icc (-B) B) = 0 := by
    apply measure_interval_zero _ (C := (|c| * (‖T‖*‖f‖)*(firstMoment/K))^2) (by linarith)
    intro a b ha hab hb
    have hs : 2*K + |c*a| ≤ A := by
      rw [abs_mul]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨ha, hab.trans hb⟩) (abs_nonneg _))).trans hsep
    rw [← Y.norm_proj_sq measurableSet_Icc]
    apply (pow_le_pow_left₀ (norm_nonneg _) (X.norm_proj_Icc_linearPart Y hK hab hs T f hf) 2).trans
    exact le_of_eq (by ring)
  have he : low B = Set.Icc (-B) B := Set.ext fun t ↦ (abs_le : |t| ≤ B ↔ -B ≤ t ∧ t ≤ B)
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [Y.norm_proj_sq, he]
  exact hz

end Action
end KLP.Spectral
