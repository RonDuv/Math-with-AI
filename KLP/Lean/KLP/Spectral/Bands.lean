import KLP.Spectral.Cutoff

/-! Quantitative consequences of the smooth cutoff, including high-frequency tails
from first differences and leakage through a multiplier. -/
noncomputable section
open MeasureTheory

namespace KLP.Spectral

def high (A : ℝ) : Set ℝ := {t | A ≤ |t|}

theorem measurable_high (A : ℝ) : MeasurableSet (high A) :=
  measurableSet_le measurable_const continuous_abs.measurable

theorem integral_cutoff {K : ℝ} (hK : 0 < K) : (∫ t, cutoff K t) = 1 := by
  simpa [symbol_apply] using symbol_cutoff_one hK
    (show |(0:ℝ)| ≤ K by simpa using hK.le)

namespace Action

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (X : Action ℝ H) (Y : Action ℝ F)

theorem norm_sub_act_neg (t : ℝ) (f : H) : ‖f - X.act (-t) f‖ = ‖f - X.act t f‖ := by
  rw [← (X.act t).norm_map (f - X.act (-t) f), map_sub, ← X.add_act, add_neg_cancel,
    X.zero_act, norm_sub_rev]

theorem norm_sub_act_nat (n : ℕ) (t : ℝ) (f : H) :
    ‖f - X.act (n*t) f‖ ≤ n*‖f - X.act t f‖ := by
  induction n with
  | zero => simp [X.zero_act]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul, X.add_act]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (X.act (n*t) f) _).trans
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact add_le_add_left ih _

/-- A local Lipschitz bound on positive parameters implies the global one with
the same constant. -/
theorem norm_sub_act_global (f : H) {L δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t, 0 ≤ t → t ≤ δ → ‖f - X.act t f‖ ≤ L*t) (t : ℝ) :
    ‖f - X.act t f‖ ≤ L*|t| := by
  have he : ‖f - X.act t f‖ = ‖f - X.act |t| f‖ := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    rw [abs_of_nonpos ht, X.norm_sub_act_neg]
  rw [he]
  obtain ⟨n, hn⟩ := exists_nat_gt (|t|/δ)
  have hp : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : |t|/n ≤ δ := by
    rw [div_le_iff₀ hp, mul_comm]
    exact ((div_lt_iff₀ hδ).mp hn).le
  have hb := (X.norm_sub_act_nat n (|t|/n) f).trans (mul_le_mul_of_nonneg_left
    (h _ (by positivity) hl) hp.le)
  rwa [mul_div_cancel₀ _ hp.ne', mul_left_comm _ L, mul_div_cancel₀ _ hp.ne'] at hb

variable [CompleteSpace H] [CompleteSpace F]

theorem norm_proj_mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (U : Action V H)
    {s t : Set V} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) (f : H) :
    ‖U.proj hs f‖ ≤ ‖U.proj ht f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [U.norm_proj_sq, U.norm_proj_sq]
  exact measureReal_mono hst

theorem norm_cutoff_le (f : H) {A K : ℝ} (hK : 0 < K) (hA : 2*K ≤ A) :
    ‖X.average (cutoff K) f‖ ≤ ‖X.proj (measurable_low A) f‖ := by
  have h := X.norm_average_le_of_split (measurable_low A) (integrable_cutoff hK) f
    zero_le_one (le_refl 0) (fun ξ _ ↦ norm_symbol_cutoff_le hK ξ)
    (fun ξ hξ ↦ by
      rw [symbol_cutoff_zero hK (hA.trans (lt_of_not_ge hξ).le), norm_zero])
  simpa using h

theorem norm_low_le_cutoff (f : H) {B K : ℝ} (hK : 0 < K) (hB : B ≤ K) :
    ‖X.proj (measurable_low B) f‖ ≤ ‖X.average (cutoff K) f‖ := by
  rw [← X.proj_average_eq_self (measurable_low B) (integrable_cutoff hK) f
    (fun _ hξ ↦ symbol_cutoff_one hK (le_trans hξ hB))]
  exact X.norm_proj_le _ _

theorem norm_sub_cutoff_le (f : H) {K L : ℝ} (hK : 0 < K)
    (h : ∀ t, ‖f - X.act t f‖ ≤ L * |t|) :
    ‖f - X.average (cutoff K) f‖ ≤ L * (firstMoment/K) := by
  have hi := integrable_cutoff hK
  have he : (∫ t, cutoff K t • f) = f := by
    rw [integral_smul_const, integral_cutoff hK, one_smul]
  conv_lhs => arg 1; lhs; rw [← he]
  rw [average, ← integral_sub (hi.smul_const f) (X.integrable_smul_act hi f),
    ← cutoff_moment hK, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((cutoff_moment_integrable hK).const_mul L)
  filter_upwards with t
  rw [← smul_sub, norm_smul]
  exact (mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)).trans (le_of_eq (by ring))

theorem norm_proj_high_of_lip (f : H) {A L : ℝ} (hA : 0 < A)
    (h : ∀ t, ‖f - X.act t f‖ ≤ L * |t|) :
    ‖X.proj (measurable_high A) f‖ ≤ L * (firstMoment/(A/2)) := by
  have hK : 0 < A/2 := by positivity
  have hz := X.proj_average_eq_zero (measurable_high A) (integrable_cutoff hK) f
    (fun ξ hξ ↦ symbol_cutoff_zero hK (by
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hξ))
  have hb := (X.norm_proj_le (measurable_high A) _).trans (X.norm_sub_cutoff_le f hK h)
  rwa [map_sub, hz, sub_zero] at hb

/-- Multiplication by a function with one bounded first difference is almost
diagonal in frequency. This form permits any continuous linear intertwiner. -/
theorem norm_cutoff_commutator (T : H →L[ℂ] F) (f : H) {K L : ℝ} (hK : 0 < K)
    (h : ∀ t, ‖Y.act t (T f) - T (X.act t f)‖ ≤ L * |t|) :
    ‖Y.average (cutoff K) (T f) - T (X.average (cutoff K) f)‖ ≤ L * (firstMoment/K) := by
  have hi := integrable_cutoff hK
  have hf := X.integrable_smul_act hi f
  rw [average, average, ← T.integral_comp_comm hf,
    ← integral_sub (Y.integrable_smul_act hi (T f)) (T.integrable_comp hf),
    ← cutoff_moment hK, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((cutoff_moment_integrable hK).const_mul L)
  filter_upwards with t
  rw [map_smul, ← smul_sub, norm_smul]
  exact (mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)).trans (le_of_eq (by ring))

theorem norm_proj_low_multiplier (T : H →L[ℂ] F) (f : H) {A B K L : ℝ}
    (hK : 0 < K) (hB : B ≤ K) (hA : 2*K ≤ A)
    (h : ∀ t, ‖Y.act t (T f) - T (X.act t f)‖ ≤ L * |t|) :
    ‖Y.proj (measurable_low B) (T f)‖ ≤
      ‖T‖ * ‖X.proj (measurable_low A) f‖ + L * (firstMoment/K) := by
  apply (Y.norm_low_le_cutoff (T f) hK hB).trans
  apply (norm_le_norm_add_norm_sub' _ (T (X.average (cutoff K) f))).trans
  exact add_le_add ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (X.norm_cutoff_le f hK hA) (norm_nonneg _)))
    (X.norm_cutoff_commutator Y T f hK h)

end Action
end KLP.Spectral
