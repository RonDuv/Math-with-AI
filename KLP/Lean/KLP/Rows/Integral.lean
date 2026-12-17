import KLP.Rows.Decay
import KLP.Rows.Packing

/-! Absolute integrability of the product of negative powers of all the
initial row volumes. -/
open KLP.Haar Matrix MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Rows

variable {d : ℕ}

def coordinatesAt (j : Fin d) (z : Partial d j.val × (Fin j.val → ℝ)) :=
  (z.1, change j (fill z.1) *ᵥ z.2)

theorem continuous_rowP (d : ℕ) : Continuous (rowP (d := d)) := by
  refine (continuous_pPart d).comp ?_
  apply Continuous.subtype_mk
  exact (continuous_const.add (continuous_strict d)).matrix_transpose

theorem continuous_change (j : Fin d) : Continuous (change j) := by
  have hp : Continuous (fun p : positive d => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply continuous_matrix
  intro i k
  exact (hp.comp (continuous_rowP d)).matrix_elem _ _

theorem continuous_coordinatesAt (j : Fin d) : Continuous (coordinatesAt j) := by
  refine continuous_fst.prodMk ?_
  exact ((continuous_change j).comp ((continuous_fill d j.val).comp continuous_fst)).matrix_mulVec
    continuous_snd

theorem change_volume (j : Fin d) (v : Partial d j.val) (A : Set (Fin j.val → ℝ)) :
    volume ((fun y => change j (fill v) *ᵥ y) ⁻¹' A) = volume A := by
  let T := Matrix.toLin' (change j (fill v))
  have hdet : LinearMap.det T = 1 := by
    unfold T
    rw [LinearMap.det_toLin']
    exact (before_fill v).change_det
  change volume (T ⁻¹' A) = volume A
  rw [Measure.addHaar_preimage_linearMap volume (hdet.trans_ne one_ne_zero), hdet]
  simp

theorem coordinatesAt_preserves (j : Fin d) : MeasurePreserving (coordinatesAt j) := by
  refine ⟨(continuous_coordinatesAt j).measurable, ?_⟩
  apply Eq.trans (map_fibres_const (c := 1)
    (continuous_coordinatesAt j).measurable (MeasurePreserving.id volume)
    (fun _ _ => rfl) (fun x A _ => ?_))
  · exact one_smul _ _
  · rw [one_mul]
    exact change_volume j x A

theorem integrable_partial {c : ℝ} (hc : 1/2 < c) (n : ℕ) (hn : n ≤ d) :
    Integrable (fun v : Partial d n => rowDensity c (fill v)) := by
  induction n with
  | zero =>
    have : IsEmpty (Early d 0) := ⟨fun i => Nat.not_lt_zero _ i.property⟩
    have : IsFiniteMeasure (volume : Measure (Partial d 0)) := by
      rw [isFiniteMeasure_iff]
      exact (MeasureTheory.Measure.pi_empty_univ _).trans_lt ENNReal.one_lt_top
    have hf (v : Partial d 0) : fill v = 0 := by ext; simp [fill]
    simp only [hf]
    exact integrable_const _
  | succ n ih =>
    let j : Fin d := ⟨n,hn⟩
    let f := fun v : Partial d (n+1) => rowDensity c (fill v)
    have hf : Continuous f := (continuous_rowDensity d c).comp (continuous_fill _ _)
    have hp := (pack_preserves j).comp (coordinatesAt_preserves j)
    refine (hp.integrable_comp hf.aestronglyMeasurable).mp ?_
    have hI := (ih (Nat.le_of_succ_le hn)).mul_prod (integrable_column hc n)
    refine hI.mono' (hf.measurable.comp hp.measurable).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall ?_
    rintro ⟨v,y⟩
    change ‖rowDensity c (fill (pack j (v,change j (fill v) *ᵥ y)))‖ ≤ _
    rw [fill_pack, Real.norm_eq_abs, abs_of_pos (show 0 < rowDensity c (append j (fill v) (change j (fill v) *ᵥ y)) from Real.exp_pos _)]
    exact density_step (j := j) (before_fill v) (by linarith : 0 ≤ c) y

/-- In arbitrary dimension the row integral is finite at each c > 1/2. -/
theorem integrable_rows (d : ℕ) {c : ℝ} (hc : 1/2 < c) :
    Integrable (rowDensity c (d := d)) :=
  ((fill_preserves d).integrable_comp
    (continuous_rowDensity d c).aestronglyMeasurable).mp (integrable_partial hc d le_rfl)

end KLP.Rows
