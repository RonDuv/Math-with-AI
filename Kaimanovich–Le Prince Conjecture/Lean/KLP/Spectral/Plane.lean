import KLP.Spectral.Column
import KLP.Spectral.Low

/-! Matrix realizations of the two shears and of the diagonal action on dual cones. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral

variable {d : ℕ} {l : Fin d} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {I : ι → Fin d}

abbrev coord (i : ι) (x : Coords ι) := x i

theorem axis_left (x : Coords ι) (i : ι) : inner ℝ (axis i) x = x i := by
  rw [real_inner_comm, axis_inner]

private theorem sum_pair (i j : ι) (hij : i ≠ j) (hp : ∀ k, k = i ∨ k = j) (x : Coords ι) :
    x = x i • axis i + x j • axis j := by
  ext k
  rcases hp k with rfl | rfl <;> simp [axis, hij, hij.symm]

namespace SLRep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R : SLRep d H) (hI : ∀ i, I i ≠ l)

theorem column_pair (i j : ι) (hij : i ≠ j) (hp : ∀ k, k = i ∨ k = j) (x : Coords ι) (f : H) :
    (R.column hI).act x f = R.act (root (hI i) (x i)) (R.act (root (hI j) (x j)) f) := by
  calc
    _ = (R.column hI).act (x i • axis i + x j • axis j) f :=
      congrArg (fun t ↦ (R.column hI).act t f) (sum_pair i j hij hp x)
    _ = _ := by rw [Action.add_act, R.column_act_axis, R.column_act_axis]

private theorem column_shear (i j : ι) (hij : I i ≠ I j) (hp : ∀ k, k = i ∨ k = j)
    (s : ℝ) (t : Coords ι) (f : H) :
    (R.column hI).act t (R.act (root hij s) f) =
      R.act (root hij s) ((R.column hI).act (t - (s*t j) • axis i) f) := by
  have hne : i ≠ j := fun h ↦ hij (congrArg I h)
  rw [R.column_pair hI i j hne hp, R.column_pair hI i j hne hp,
    ← R.mul_act, ← R.mul_act, ← R.mul_act, ← R.mul_act]
  rw [mul_assoc, root_shear hij (hI i) (hI j), ← mul_assoc, root_comm
    (hI i) hij (hI i).symm hij.symm, mul_assoc, ← mul_assoc (root (hI i) _),
    ← root_add]
  simp [axis, hne.symm, sub_eq_add_neg, mul_assoc]

variable [CompleteSpace H]

theorem column_shears (i j : ι) (hij : I i ≠ I j) (hp : ∀ k, k = i ∨ k = j) :
    (R.column hI).Shears (coord i) (coord j) (R.rootAct hij).act := by
  intro s
  let π := fun ξ : Coords ι ↦ ξ - (s*ξ i) • axis j
  have hπ : Measurable π := measurable_id.sub ((measurable_const.mul
    (measurable_coord i)).smul measurable_const)
  have hne : i ≠ j := fun h ↦ hij (congrArg I h)
  refine ⟨π, hπ, fun ξ ↦ ?_, fun ξ ↦ ?_, fun f ↦ ?_⟩
  · simp [π, coord, axis, hne]
  · simp [π, coord, axis]
  apply (R.column hI).law_intertwine (R.column hI) hπ
  intro t
  refine ⟨t - (s*t j) • axis i, fun ξ ↦ ?_, R.column_shear hI i j hij hp s t⟩
  unfold π
  rw [inner_sub_left, real_inner_smul_left, axis_left,
    inner_sub_right, real_inner_smul_right, axis_inner]
  ring

theorem column_no_atom (i j : ι) {f : H} (hf : R.Centered f) :
    (R.column hI).law f {ξ | coord i ξ = 0 ∧ coord j ξ = 0} = 0 := by
  have h := hf.law_zero (hI i)
  rw [← R.column_line hI i, Action.law_line,
    Measure.map_apply (by fun_prop) (measurableSet_singleton (0 : ℝ))] at h
  refine measure_mono_null ?_ h
  intro ξ hξ
  change inner ℝ ξ (axis i) = 0
  rw [axis_inner]
  exact hξ.1

theorem column_diagonal (i j : ι) (hne : i ≠ j) (hp : ∀ k, k = i ∨ k = j)
    (D : G d) (w : Fin d → ℝ) (hD : D.val = Matrix.diagonal w)
    {c e : ℝ} (hc : w (I i) * c = w l) (he : w (I j) * e = w l) :
    ∃ π : Coords ι → Coords ι, Measurable π ∧
      (∀ ξ, coord i (π ξ) = c * coord i ξ) ∧ (∀ ξ, coord j (π ξ) = e * coord j ξ) ∧
      ∀ f, (R.column hI).law (R.act D f) = ((R.column hI).law f).map π := by
  let π := fun x : Coords ι ↦ (c*x i) • axis i + (e*x j) • axis j
  have hπ : Measurable π := ((measurable_const.mul (measurable_coord i)).smul
    measurable_const).add ((measurable_const.mul (measurable_coord j)).smul measurable_const)
  have hi (ξ) : coord i (π ξ) = c * coord i ξ := by simp [coord, π, axis, hne]
  have hj (ξ) : coord j (π ξ) = e * coord j ξ := by simp [coord, π, axis, hne.symm]
  refine ⟨π, hπ, hi, hj, fun f ↦ ?_⟩
  apply (R.column hI).law_intertwine (R.column hI) hπ
  intro t
  refine ⟨π t, fun ξ ↦ ?_, fun x ↦ ?_⟩
  · simp only [π, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      axis_left, axis_inner]
    ring
  have hi' : (π t) i = c*t i := hi t
  have hj' : (π t) j = e*t j := hj t
  rw [R.column_pair hI i j hne hp, R.column_pair hI i j hne hp, hi', hj',
    ← R.mul_act, ← R.mul_act, ← R.mul_act, ← R.mul_act, mul_assoc,
    root_diagonal (hI j) D w hD (s := t j) (t := e*t j) (by rw [← mul_assoc, he, mul_comm]),
    ← mul_assoc, root_diagonal (hI i) D w hD (s := t i) (t := c*t i)
      (by rw [← mul_assoc, hc, mul_comm]), mul_assoc]

end SLRep
end KLP.Spectral
