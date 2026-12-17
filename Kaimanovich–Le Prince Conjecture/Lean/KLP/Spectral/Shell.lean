import KLP.Spectral.Bands
import KLP.Spectral.Column

/-! Joint shell projections. Shell zero also absorbs frequencies below one.
Negative indices give zero operators for every positive step size. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace Function

namespace KLP.Spectral

def shellIndex (L t : ℝ) : ℤ := ⌊Real.log (max 1 |t|) / L⌋

theorem shellIndex_nonneg {L : ℝ} (hL : 0 < L) (t : ℝ) : 0 ≤ shellIndex L t :=
  Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (le_max_left _ _)) hL.le)

theorem measurable_shellIndex (L : ℝ) : Measurable (shellIndex L) := by
  have h : Measurable (Int.floor : ℝ → ℤ) :=
    measurable_to_countable fun z ↦ by
      simpa only [Int.preimage_floor_singleton] using measurableSet_Ico
  exact h.comp ((Real.measurable_log.comp (measurable_const.max continuous_abs.measurable)).div_const L)

theorem shellIndex_upper {L : ℝ} (hL : 0 < L) (t : ℝ) :
    |t| < Real.exp (L * ((shellIndex L t : ℝ) + 1)) := by
  have ha : 0 < max 1 |t| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply (le_max_right 1 |t|).trans_lt
  rw [← Real.log_lt_iff_lt_exp ha, mul_comm, ← div_lt_iff₀ hL]
  exact Int.lt_floor_add_one _

theorem shellIndex_lower {L t : ℝ} (hL : 0 < L) (ht : 0 < shellIndex L t) :
    Real.exp (L * (shellIndex L t : ℝ)) ≤ |t| := by
  have ha : 0 < max 1 |t| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm : Real.exp (L * (shellIndex L t : ℝ)) ≤ max 1 |t| := by
    rw [← Real.le_log_iff_exp_le ha, mul_comm, ← le_div_iff₀ hL]
    exact Int.floor_le _
  have hp : 0 < (shellIndex L t : ℝ) := by exact_mod_cast ht
  exact (le_max_iff.mp hm).resolve_left
    (not_le_of_gt (Real.one_lt_exp_iff.mpr (mul_pos hL hp)))

variable {ι : Type*} [Fintype ι]

def shellLabel (L : ℝ) (x : Coords ι) : ι → ℤ := fun i ↦ shellIndex L (x i)

def shell (L : ℝ) (b : ι → ℤ) : Set (Coords ι) := {x | shellLabel L x = b}

theorem measurable_shell (L : ℝ) (b : ι → ℤ) : MeasurableSet (shell L b) := by
  have hm : Measurable (shellLabel (ι := ι) L) :=
    Measurable.of_eval (fun i ↦ (measurable_shellIndex L).comp (measurable_coord i))
  exact hm (measurableSet_singleton b)

theorem shell_pairwise (L : ℝ) : Pairwise (Disjoint on (shell (ι := ι) L)) := by
  intro a b hab
  exact Set.disjoint_left.mpr fun _ ha hb ↦ hab (Eq.trans (Eq.symm ha) hb)

theorem shell_cover (L : ℝ) : ⋃ b, shell (ι := ι) L b = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨shellLabel L x, rfl⟩

theorem mem_shell_index {L : ℝ} {b : ι → ℤ} {x : Coords ι} (hx : x ∈ shell L b) (i : ι) :
    shellIndex L (x i) = b i := congrFun hx i

namespace Action
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : Action (Coords ι) H)

def shellProj (L : ℝ) (b : ι → ℤ) : H →L[ℂ] H := U.proj (measurable_shell L b)

theorem shell_norm_le (L : ℝ) (b : ι → ℤ) (f : H) : ‖U.shellProj L b f‖ ≤ ‖f‖ :=
  U.norm_proj_le _ _

theorem shell_negative {L : ℝ} (hL : 0 < L) {b : ι → ℤ} {i : ι} (hi : b i < 0) :
    U.shellProj L b = 0 := by
  ext f
  apply U.proj_eq_zero (measurable_shell L b)
  have h : shell L b = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    rw [← mem_shell_index hx i] at hi
    exact hi.not_ge (shellIndex_nonneg hL (x i))
  simp [h, Supported]

theorem shell_parseval (L : ℝ) (f : H) :
    HasSum (fun b ↦ ‖U.shellProj L b f‖^2) (‖f‖^2) :=
  U.hasSum_norm_proj_sq (measurable_shell L) (shell_pairwise L) (shell_cover L) f

theorem shell_orthogonal {L : ℝ} {a b : ι → ℤ} (hab : a ≠ b) (f g : H) :
    ⟪U.shellProj L a f, U.shellProj L b g⟫ = 0 :=
  U.inner_proj_disjoint _ _ (shell_pairwise L hab) _ _

/-- Square summation along an injective map. -/
theorem shell_sum_sq {κ : Type*} (S : Finset κ) (L : ℝ)
    {b : κ → ι → ℤ} (hb : Function.Injective b) (f : κ → H) :
    ‖∑ a ∈ S, U.shellProj L (b a) (f a)‖^2 =
      ∑ a ∈ S, ‖U.shellProj L (b a) (f a)‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [inner_sum, Finset.sum_eq_single_of_mem a ha, inner_self_eq_norm_sq]
  intro c _ hca
  exact U.shell_orthogonal (fun h ↦ hca (hb h.symm)) _ _

variable [DecidableEq ι]

theorem shell_le_low {L : ℝ} (hL : 0 < L) (b : ι → ℤ) (i : ι) (f : H)
    {B : ℝ} (hB : Real.exp (L * ((b i : ℝ) + 1)) ≤ B) :
    ‖U.shellProj L b f‖ ≤ ‖(U.line (axis i)).proj (measurable_low B) f‖ := by
  rw [U.proj_line]
  apply U.norm_proj_mono (measurable_shell _ _) _ _ f
  intro x hx
  change |inner ℝ x (axis i)| ≤ B
  rw [axis_inner]
  rw [← mem_shell_index hx i] at hB
  exact (shellIndex_upper hL (x i)).le.trans hB

theorem shell_le_high {L : ℝ} (hL : 0 < L) (b : ι → ℤ) (i : ι) (f : H) (hi : 0 < b i)
    {A : ℝ} (hA : A ≤ Real.exp (L * (b i : ℝ))) :
    ‖U.shellProj L b f‖ ≤ ‖(U.line (axis i)).proj (measurable_high A) f‖ := by
  rw [U.proj_line]
  apply U.norm_proj_mono (measurable_shell _ _) _ _ f
  intro x hx
  change A ≤ |inner ℝ x (axis i)|
  rw [axis_inner]
  rw [← mem_shell_index hx i] at hA hi
  exact hA.trans (shellIndex_lower hL hi)


theorem shell_high_decay {L : ℝ} (hL : 0 < L) (b : ι → ℤ) (i : ι) (f : H) (hi : 0 < b i)
    {A M : ℝ} (hA : 0 < A) (hupper : A ≤ Real.exp (L * (b i : ℝ)))
    (hlip : ∀ t : ℝ, ‖f - U.act (t • axis i) f‖ ≤ M * |t|) :
    ‖U.shellProj L b f‖ ≤ M * (firstMoment/(A/2)) :=
  (U.shell_le_high hL b i f hi hupper).trans
    ((U.line (axis i)).norm_proj_high_of_lip f hA hlip)

end Action
end KLP.Spectral
