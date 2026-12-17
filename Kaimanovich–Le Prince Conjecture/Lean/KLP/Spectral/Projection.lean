import KLP.Spectral.Cyclic

/-! Orthogonal projections for Borel frequency sets. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ENNReal NNReal

namespace KLP.Spectral.Action

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {s t : Set V} {x y z : H} {U : Action V H}

/-- The scalar spectral measure has full mass in the specified frequency set. -/
def Supported (U : Action V H) (s : Set V) (x : H) : Prop := U.law x sᶜ = 0

theorem Supported.mono (hx : U.Supported s x) (hst : s ⊆ t) : U.Supported t x :=
  measure_mono_null (Set.compl_subset_compl.mpr hst) hx

theorem Supported.add (hx : U.Supported s x) (hy : U.Supported s y) :
    U.Supported s (x + y) := by
  have h := congrArg (fun μ : Measure V ↦ μ sᶜ) (U.law_parallelogram x y)
  change U.law x sᶜ = 0 at hx
  change U.law y sᶜ = 0 at hy
  change (U.law (x+y) + U.law (x-y)) sᶜ = _ at h
  simp only [add_apply, hx, hy, zero_add, add_eq_zero] at h
  exact h.1

theorem Supported.smul (hx : U.Supported s x) (a : ℂ) :
    U.Supported s (a • x) := by
  unfold Supported at *
  rw [U.law_smul, smul_apply, hx, smul_zero]

theorem Supported.sub (hx : U.Supported s x) (hy : U.Supported s y) :
    U.Supported s (x-y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.smul (-1))

theorem Supported.translate (hx : U.Supported s x) (a : V) :
    U.Supported s (U.act a x) := by
  unfold Supported at *
  rw [U.law_translate, hx]

theorem Supported.eq_zero (hx : U.Supported s x) (hy : U.Supported sᶜ x) : x = 0 := by
  unfold Supported at *
  rw [compl_compl] at hy
  have h : U.law x Set.univ = 0 := by
    rw [← Set.union_compl_self s]
    exact measure_union_null hy hx
  have hm := U.law_mass x
  rw [measureReal_def, h, ENNReal.toReal_zero] at hm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm.symm)

variable (U)

theorem supported_zero (s : Set V) : U.Supported s 0 := by simp [Supported]

theorem supported_part (hs : MeasurableSet s) (x : H) : U.Supported s (U.part hs x) := by
  simp [Supported, law_part, Measure.restrict_apply hs.compl]

theorem part_unique (hs : MeasurableSet s) (h : x = y + z)
    (hy : U.Supported s y) (hz : U.Supported sᶜ z) : U.part hs x = y := by
  apply sub_eq_zero.mp
  apply ((U.supported_part hs x).sub hy).eq_zero
  have he : U.part hs x - y = z - U.part hs.compl x := by
    calc
      _ = (U.part hs x + U.part hs.compl x) - y - U.part hs.compl x := by abel
      _ = _ := by rw [U.part_add_compl hs, h]; abel
  rw [he]
  exact hz.sub (U.supported_part hs.compl x)

theorem part_add (hs : MeasurableSet s) (x y : H) :
    U.part hs (x + y) = U.part hs x + U.part hs y := by
  apply U.part_unique hs (z := U.part hs.compl x + U.part hs.compl y)
  · rw [add_add_add_comm, U.part_add_compl hs, U.part_add_compl hs]
  · exact (U.supported_part hs x).add (U.supported_part hs y)
  · exact (U.supported_part hs.compl x).add (U.supported_part hs.compl y)

theorem part_smul (hs : MeasurableSet s) (a : ℂ) (x : H) :
    U.part hs (a • x) = a • U.part hs x := by
  apply U.part_unique hs (z := a • U.part hs.compl x)
  · rw [← smul_add, U.part_add_compl hs]
  · exact (U.supported_part hs x).smul a
  · exact (U.supported_part hs.compl x).smul a

theorem norm_part_le (hs : MeasurableSet s) (x : H) : ‖U.part hs x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_part_sq, ← U.law_mass x]
  exact measureReal_mono (Set.subset_univ s)

/-- The Borel projection of an action. The measurability proof is a propositional parameter. -/
def proj (hs : MeasurableSet s) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := U.part hs
      map_add' := U.part_add hs
      map_smul' := U.part_smul hs }
    1 fun x ↦ by rw [one_mul]; exact U.norm_part_le hs x

theorem proj_apply (hs : MeasurableSet s) (x : H) : U.proj hs x = U.part hs x := rfl

theorem law_proj (hs : MeasurableSet s) (x : H) :
    U.law (U.proj hs x) = (U.law x).restrict s := U.law_part hs x

theorem norm_proj_sq (hs : MeasurableSet s) (x : H) :
    ‖U.proj hs x‖ ^ 2 = (U.law x).real s := U.norm_part_sq hs x

theorem norm_proj_le (hs : MeasurableSet s) (x : H) : ‖U.proj hs x‖ ≤ ‖x‖ :=
  U.norm_part_le hs x

theorem opNorm_proj_le (hs : MeasurableSet s) : ‖U.proj hs‖ ≤ 1 :=
  (U.proj hs).opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul]
    exact U.norm_proj_le hs x

theorem proj_add_compl (hs : MeasurableSet s) (x : H) :
    U.proj hs x + U.proj hs.compl x = x := U.part_add_compl hs x

theorem supported_proj (hs : MeasurableSet s) (x : H) :
    U.Supported s (U.proj hs x) := U.supported_part hs x

theorem proj_unique (hs : MeasurableSet s) (h : x = y + z)
    (hy : U.Supported s y) (hz : U.Supported sᶜ z) : U.proj hs x = y :=
  U.part_unique hs h hy hz

theorem proj_eq_self (hs : MeasurableSet s) (hx : U.Supported s x) :
    U.proj hs x = x :=
  U.proj_unique hs (add_zero x).symm hx (U.supported_zero sᶜ)

theorem proj_eq_zero (hs : MeasurableSet s) (hx : U.Supported sᶜ x) :
    U.proj hs x = 0 :=
  U.proj_unique hs (zero_add x).symm (U.supported_zero s) hx

theorem proj_act (hs : MeasurableSet s) (a : V) (x : H) :
    U.proj hs (U.act a x) = U.act a (U.proj hs x) := by
  apply U.proj_unique hs (z := U.act a (U.proj hs.compl x))
  · rw [← map_add, proj_add_compl]
  · exact (U.supported_proj hs x).translate a
  · exact (U.supported_proj hs.compl x).translate a

end KLP.Spectral.Action
