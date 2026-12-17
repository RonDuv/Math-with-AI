import KLP.Returns.Pack

/-! Volume-preserving motion of triangular coordinates at fixed input time. -/
noncomputable section
open MeasureTheory KLP.Haar
open scoped KLP.Haar.Borel

namespace KLP.Returns

abbrev Base := ℝ × Heights × Other

def arrange : Point ≃ᵐ Base × (ℝ × Row) where
  toFun x := ((x.1.2,x.2.1,x.2.2.1),x.1.1,x.2.2.2)
  invFun x := ((x.2.1,x.1.1),x.1.2.1,x.1.2.2,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun x : Point ↦ ((x.1.2,x.2.1,x.2.2.1),x.1.1,x.2.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : Base × (ℝ × Row) ↦ ((x.2.1,x.1.1),x.1.2.1,x.1.2.2,x.2.2))
    fun_prop

theorem arrange_preserving : MeasurePreserving arrange := by
  have h₁ := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).prod ((measurePreserving_prodAssoc
      (volume : Measure Heights) (volume : Measure Other) (volume : Measure Row)).symm)
  have h₂ := preserving_middle (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure (Heights × Other)) (volume : Measure Row)
  exact h₂.comp h₁

theorem moving_fst (k : Moving) : k.val.val.val.1 = 1 := not_not.mp k.property

theorem moving_snd (k : Moving) : 1 < k.val.val.val.2 := by
  have h := k.val.val.property
  rwa [moving_fst k] at h

def above (k : Moving) : Static :=
  ⟨⟨⟨(0,k.val.val.val.2), lt_trans zero_lt_one (moving_snd k)⟩,
      fun h ↦ (moving_snd k).ne' (congrArg (fun r : Root 7 ↦ r.val.2) h)⟩, zero_ne_one⟩

def crossEntry (b : Base) : ℝ := b.1 * Real.exp (b.2.1 0)

def pivot (v : ℝ) (b : Base) (a : ℝ) : ℝ := a - crossEntry b * v

def clock (v : ℝ) (b : Base) (a : ℝ) : ℝ :=
  Real.exp (b.2.1 0) * v / (a * pivot v b a)

def rowAbove (b : Base) : Row := fun k ↦ b.2.2 (above k)

def moveFibre (v : ℝ) (b : Base) (x : ℝ × Row) : ℝ × Row :=
  (pivot v b x.1, x.2 + clock v b x.1 • rowAbove b)

theorem measurable_moveFibre (v : ℝ) :
    Measurable (fun x : Base × (ℝ × Row) ↦ moveFibre v x.1 x.2) := by
  have h : Measurable (fun b : Base ↦ rowAbove b) :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply (above k)).comp
      (measurable_snd.comp measurable_snd)
  unfold moveFibre clock pivot crossEntry
  fun_prop

theorem moveFibre_preserving (v : ℝ) (b : Base) : MeasurePreserving (moveFibre v b) := by
  have hm : Measurable (moveFibre v b) := by
    unfold moveFibre clock pivot
    fun_prop
  have hp : MeasurePreserving (pivot v b) volume volume := by
    change MeasurePreserving (fun x ↦ x - crossEntry b * v) volume volume
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-(crossEntry b * v))
  refine ⟨hm, ?_⟩
  refine (map_fibres_const (ν := (volume : Measure Row)) (c := 1) hm hp
    (fun _ _ ↦ rfl) ?_).trans (one_smul _ _)
  intro a A hA
  rw [one_mul]
  exact (measurePreserving_add_right volume (clock v b a • rowAbove b)).measure_preimage
    hA.nullMeasurableSet

def gaussShift (v : ℝ) : Point → Point :=
  arrange.symm ∘ (fun x : Base × (ℝ × Row) ↦ (x.1, moveFibre v x.1 x.2)) ∘ arrange

theorem gaussShift_preserving (v : ℝ) : MeasurePreserving (gaussShift v) := by
  have h : MeasurePreserving (fun x : Base × (ℝ × Row) ↦ (x.1, moveFibre v x.1 x.2)) := by
    have hm := (measurable_fst (α := Base) (β := ℝ × Row)).prodMk (measurable_moveFibre v)
    refine ⟨hm, ?_⟩
    refine (map_fibres_const (ν := (volume : Measure (ℝ × Row))) (c := 1) hm
      (MeasurePreserving.id (volume : Measure Base)) (fun _ _ ↦ rfl) ?_).trans (one_smul _ _)
    intro b A hA
    rw [one_mul]
    exact (moveFibre_preserving v b).measure_preimage hA.nullMeasurableSet
  exact arrange_preserving.symm.comp (h.comp arrange_preserving)

theorem pivot_neg (v : ℝ) (b : Base) (a : ℝ) :
    pivot (-v) b (pivot v b a) = a := by unfold pivot; ring

theorem clock_neg (v : ℝ) (b : Base) (a : ℝ) :
    clock (-v) b (pivot v b a) = -clock v b a := by
  unfold clock
  rw [pivot_neg, mul_comm (pivot v b a), mul_neg, neg_div]

theorem gaussShift_neg (v : ℝ) (x : Point) : gaussShift (-v) (gaussShift v x) = x := by
  apply arrange.injective
  simp only [gaussShift, Function.comp_apply, MeasurableEquiv.apply_symm_apply, moveFibre,
    clock_neg, pivot_neg, neg_smul, add_neg_cancel_right]

end KLP.Returns
