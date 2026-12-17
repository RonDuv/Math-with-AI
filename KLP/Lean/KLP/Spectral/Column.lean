import KLP.Spectral.Mautner
import KLP.Spectral.Heisenberg
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Commuting families in one matrix column. The parameter space is Euclidean
so that its coordinate projections agree with the scalar spectral marginals. -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral

variable {d : ℕ} {l : Fin d} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {I : ι → Fin d} (hI : ∀ i, I i ≠ l)

abbrev Coords (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι
abbrev axis (i : ι) : Coords ι := EuclideanSpace.single i 1

theorem axis_inner (x : Coords ι) (i : ι) : inner ℝ x (axis i) = x i := by
  simp [axis, EuclideanSpace.inner_single_right]

omit [DecidableEq ι] in
theorem measurable_coord (i : ι) : Measurable (fun x : Coords ι ↦ x i) :=
  (PiLp.continuous_apply 2 _ i).measurable

def columnProd (S : Finset ι) (x : Coords ι) : G d :=
  S.noncommProd (fun i ↦ root (hI i) (x i))
    (fun i _ j _ _ ↦ root_comm (hI i) (hI j) (hI j).symm (hI i).symm _ _)

theorem columnProd_continuous (S : Finset ι) : Continuous (columnProd hI S) := by
  induction S using Finset.induction_on with
  | empty => exact continuous_const
  | @insert i S hi ih =>
    have he : columnProd hI (insert i S) = fun x ↦ root (hI i) (x i) * columnProd hI S x := by
      funext x
      exact Finset.noncommProd_insert_of_notMem S i _ _ hi
    rw [he]
    exact ((root_continuous (hI i)).comp (PiLp.continuous_apply 2 _ i)).mul ih

omit [DecidableEq ι] in
theorem columnProd_zero (S : Finset ι) : columnProd hI S 0 = 1 := by
  apply (Finset.noncommProd_eq_pow_card _ _ _ 1 _).trans (one_pow _)
  intro i _
  exact root_zero _

omit [DecidableEq ι] in
theorem columnProd_add (S : Finset ι) (x y : Coords ι) :
    columnProd hI S (x+y) = columnProd hI S x * columnProd hI S y := by
  let f := fun i ↦ root (hI i) (x i)
  let g := fun i ↦ root (hI i) (y i)
  have hff : (S : Set ι).Pairwise (Function.onFun Commute f) :=
    fun i _ j _ _ ↦ root_comm (hI i) (hI j) (hI j).symm (hI i).symm _ _
  have hgg : (S : Set ι).Pairwise (Function.onFun Commute g) :=
    fun i _ j _ _ ↦ root_comm (hI i) (hI j) (hI j).symm (hI i).symm _ _
  have hgf : (S : Set ι).Pairwise (fun i j ↦ Commute (g i) (f j)) :=
    fun i _ j _ _ ↦ root_comm (hI i) (hI j) (hI j).symm (hI i).symm _ _
  refine Eq.trans ?_ (Finset.noncommProd_mul_distrib f g hff hgg hgf)
  exact Finset.noncommProd_congr (g := f*g) rfl
    (fun i _ ↦ root_add (hI i) (x i) (y i)) _

theorem columnProd_axis (i : ι) (t : ℝ) :
    columnProd hI Finset.univ (t • axis i) = root (hI i) t := by
  let S := Finset.univ.erase i
  have hS : i ∉ S := Finset.notMem_erase i _
  have h0 : columnProd hI S (t • axis i) = 1 := by
    apply (Finset.noncommProd_eq_pow_card _ _ _ 1 _).trans (one_pow _)
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    simp [axis, h]
  rw [← Finset.insert_erase (Finset.mem_univ i)]
  calc
    _ = root (hI i) ((t • axis i) i) * columnProd hI S (t • axis i) :=
      Finset.noncommProd_insert_of_notMem S i _ _ hS
    _ = _ := by rw [h0]; simp [axis]

theorem Action.ext {V H : Type*} [AddCommGroup V] [TopologicalSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U W : Action V H}
    (h : ∀ t f, U.act t f = W.act t f) : U = W := by
  have ha : U.act = W.act := funext fun t ↦ LinearIsometryEquiv.ext (h t)
  cases U
  cases W
  congr

namespace SLRep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : SLRep d H)

/-- Joint action of any list of commuting roots in the same column. -/
def column : Action (Coords ι) H where
  act t := R.act (columnProd hI Finset.univ t)
  zero_act f := by rw [columnProd_zero, R.one_act]
  add_act s t f := by rw [columnProd_add, R.mul_act]
  strong f := (R.strong f).comp (columnProd_continuous hI _)

theorem column_act_axis (i : ι) (t : ℝ) (f : H) :
    (R.column hI).act (t • axis i) f = R.act (root (hI i) t) f := by
  change R.act (columnProd hI Finset.univ (t • axis i)) f = _
  rw [columnProd_axis]

theorem column_line (i : ι) : (R.column hI).line (axis i) = R.rootAct (hI i) :=
  Action.ext fun t f ↦ R.column_act_axis hI i t f

variable [CompleteSpace H]

theorem column_proj (i : ι) {S : Set ℝ} (hS : MeasurableSet S) (f : H) :
    (R.rootAct (hI i)).proj hS f = (R.column hI).proj (hS.preimage (measurable_coord i)) f := by
  rw [← R.column_line hI, Action.proj_line]
  simp only [axis_inner]

theorem column_law_zero (i : ι) {f : H} (hf : R.Centered f) : (R.column hI).law f {0} = 0 := by
  apply (R.column hI).law_zero_of_orthogonal
  intro y hy
  apply hf
  apply FixedRoot.fixed (hij := hI i)
  intro t
  rw [← R.column_act_axis hI i t]
  exact hy _

/-- A version in actual roots, with arbitrary auxiliary commuting directions. -/
theorem column_heisenberg (i j : ι) (hij : I i ≠ I j) (f : H)
    {A B h L : ℝ} (hA : 0 < A) (hB : 0 < B) (hh : 0 < h) (hscale : B ≤ A*h^3)
    (hL : 0 ≤ L) (hlip : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - R.act (root hij t) f‖ ≤ L*t) :
    ‖(R.rootAct (hI j)).proj (measurable_low B) f‖ ≤
      ‖(R.rootAct (hI i)).proj (measurable_low A) f‖ + h*(‖f‖ + 3*L) := by
  rw [← R.column_line hI j, ← R.column_line hI i]
  refine (R.column hI).heisenberg (axis i) (axis j) (fun s ↦ R.act (root hij s))
    ?_ f hA hB hh hscale hL hlip
  intro s t x
  rw [R.column_act_axis, ← R.mul_act, root_shear hij (hI i) (hI j), R.mul_act, R.mul_act,
    show t • (axis j - s • axis i) = (-s*t) • axis i + t • axis j by
      rw [smul_sub, smul_smul, neg_mul, neg_smul, mul_comm t s, sub_eq_add_neg, add_comm],
    Action.add_act, R.column_act_axis, R.column_act_axis]

end SLRep
end KLP.Spectral
