import KLP.Spectral.Orthogonal
import KLP.Spectral.Transport

/-! Discrete shear averaging. One estimate handles parallel strips and angular cones.
No differential operators enter this argument. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace Function ENNReal

namespace KLP.Spectral

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Positive shear times move this sector between disjoint slopes. The axis is excluded. -/
def sector (a b : Ω → ℝ) (d t : ℝ) : Set Ω :=
  {ξ | a ξ ≠ 0 ∧ |b ξ - t * a ξ| ≤ d * |a ξ|}

theorem measurableSet_sector {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (d t : ℝ) : MeasurableSet (sector a b d t) := by
  change MeasurableSet ({ξ | a ξ = 0}ᶜ ∩ {ξ | |b ξ - t * a ξ| ≤ d * |a ξ|})
  refine MeasurableSet.inter ?_ ?_
  · exact (measurableSet_eq_fun ha measurable_const).compl
  exact measurableSet_le (by fun_prop) (by fun_prop)

omit [MeasurableSpace Ω] in
private theorem sector_separated (a b : Ω → ℝ) {d : ℝ} (hd : 0 < d)
    {i j : ℕ} (hij : i < j) : Disjoint (sector a b d (3*i*d)) (sector a b d (3*j*d)) := by
  apply Set.disjoint_left.mpr
  intro ξ h₁ h₂
  rcases h₁ with ⟨h₀, h₁⟩
  rcases h₂ with ⟨_, h₂⟩
  have hji : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hsep : 3*d ≤ 3*(j : ℝ)*d - 3*(i : ℝ)*d := by nlinarith
  have hlow : 3*d*|a ξ| ≤ |(b ξ - 3*(i : ℝ)*d*a ξ) - (b ξ - 3*(j : ℝ)*d*a ξ)| := by
    rw [show (b ξ - 3*(i : ℝ)*d*a ξ) - (b ξ - 3*(j : ℝ)*d*a ξ) =
      (3*(j : ℝ)*d - 3*(i : ℝ)*d)*a ξ by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hsep.trans (le_abs_self _)) (abs_nonneg _)
  have hu := hlow.trans ((abs_sub _ _).trans (add_le_add h₁ h₂))
  nlinarith [mul_pos hd (abs_pos.mpr h₀)]

omit [MeasurableSpace Ω] in
theorem sector_pairwise (a b : Ω → ℝ) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    Pairwise (Disjoint on (fun i : Fin n ↦ sector a b d (3*(i.val : ℝ)*d))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact sector_separated a b hd h
  · exact (sector_separated a b hd h).symm

/-- Integer rounding shared by the strip, cone and finite low-frequency averages. -/
theorem exists_grid {h : ℝ} (hh : 0 < h) :
    ∃ N : ℕ, 0 < N ∧ 1 ≤ (N : ℝ)*h^2 ∧ ((N : ℝ) - 1)*h^2 ≤ 1 := by
  refine ⟨⌈1/h^2⌉₊, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity : 0 < h^2)).mp (Nat.le_ceil _)
  · rw [← le_div_iff₀ (by positivity : 0 < h^2)]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/h^2)]

theorem small_sector (μ : Measure Ω) [IsFiniteMeasure μ]
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hdh : d ≤ h^3) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 3*h ∧ μ.real (sector a b d t) ≤ h^2 * μ.real Set.univ := by
  obtain ⟨N, hn, hn₁, hn₂⟩ := exists_grid hh
  have : NeZero N := ⟨hn.ne'⟩
  let T := fun i : Fin N ↦ 3*(i.val : ℝ)*d
  let A := fun i : Fin N ↦ sector a b d (T i)
  have hs : ∑ i : Fin N, μ.real (A i) ≤ μ.real Set.univ := by
    rw [← measureReal_iUnion_fintype (f := A) (sector_pairwise a b hd N)
      (fun _ ↦ measurableSet_sector ha hb _ _)]
    exact measureReal_mono (Set.subset_univ _)
  have he : ∃ i : Fin N, μ.real (A i) ≤ h^2 * μ.real Set.univ := by
    by_contra! he
    have hlt : ∑ _ : Fin N, h^2 * μ.real Set.univ < ∑ i : Fin N, μ.real (A i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ he i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc] at hlt
    exact (not_lt_of_ge (hs.trans (le_mul_of_one_le_left measureReal_nonneg hn₁))) hlt
  obtain ⟨i, hi⟩ := he
  refine ⟨T i, by unfold T; positivity, ?_, hi⟩
  have hiN : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hit : (i.val : ℝ)*h^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : (i.val : ℝ) ≤ N - 1) (sq_nonneg h)).trans hn₂
  calc
    T i ≤ 3*(i.val : ℝ)*h^3 := mul_le_mul_of_nonneg_left hdh (by positivity)
    _ = 3*h*((i.val : ℝ)*h^2) := by ring
    _ ≤ 3*h := mul_le_of_le_one_right (by positivity) hit

namespace Action
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : Action V H)

/-- A discrete packing bound, allowing a common exceptional part of mass at most b₀². -/
theorem shear_estimate {S : Set V} (hS : MeasurableSet S)
    (μ : Measure Ω) [IsFiniteMeasure μ] {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (x : H) (T : ℝ → H) {d h b₀ L : ℝ} (hd : 0 < d) (hh : 0 < h) (hdh : d ≤ h^3)
    (hb₀ : 0 ≤ b₀) (hL : 0 ≤ L) (hm : μ.real Set.univ ≤ ‖x‖^2)
    (hLip : ∀ t, 0 ≤ t → t ≤ 3*h → ‖x - T t‖ ≤ L*t)
    (he : ∀ t, 0 ≤ t → t ≤ 3*h →
      (U.law (T t)).real S ≤ μ.real (sector a b d t) + b₀^2) :
    ‖U.proj hS x‖ ≤ b₀ + h*(‖x‖ + 3*L) := by
  obtain ⟨t, ht₀, ht₁, ht⟩ := small_sector μ ha hb hd hh hdh
  have h₁ : ‖U.proj hS (T t)‖ ≤ b₀ + h*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_proj_sq]
    have h₂ := ht.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg h))
    apply (he t ht₀ ht₁).trans
    nlinarith [mul_nonneg hb₀ (mul_nonneg hh.le (norm_nonneg x))]
  calc
    _ = ‖U.proj hS (T t) + U.proj hS (x - T t)‖ := by rw [← map_add, add_sub_cancel]
    _ ≤ ‖U.proj hS (T t)‖ + ‖U.proj hS (x - T t)‖ := norm_add_le _ _
    _ ≤ b₀ + h*‖x‖ + L*(3*h) := add_le_add h₁ ((U.norm_proj_le _ _).trans
      ((hLip t ht₀ ht₁).trans (mul_le_mul_of_nonneg_left ht₁ hL)))
    _ = _ := by ring

end Action
end KLP.Spectral
