import Problem

/-! A common shift-invariant averaging functional for the values of all set functions.
We work in the compact space of extended nonnegative reals. -/

open Filter Topology
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace KLP.Endpoint

private def along : Ultrafilter ℕ := Ultrafilter.of atTop

private theorem along_le : (along : Filter ℕ) ≤ atTop :=
  Ultrafilter.of_le _

/-- The first `N` terms, each with weight `1/N`. Only the behavior at infinity is used. -/
def average (u : ℕ → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.range N, u n

/-- Cesàro averages taken along a common ultrafilter refining the tails. -/
def mean (u : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  (along.map (average u)).lim

private theorem tendsto_average (u : ℕ → ℝ≥0∞) :
    Tendsto (average u) along (𝓝 (mean u)) :=
  (along.map (average u)).le_nhds_lim

theorem mean_mono {u v : ℕ → ℝ≥0∞} (h : ∀ n, u n ≤ v n) : mean u ≤ mean v :=
  le_of_tendsto_of_tendsto (tendsto_average u) (tendsto_average v)
    (.of_forall fun _ => mul_le_mul_right (Finset.sum_le_sum fun n _ => h n) _)

@[simp] theorem mean_const (c : ℝ≥0∞) : mean (fun _ => c) = c := by
  apply tendsto_nhds_unique (tendsto_average _)
  apply Tendsto.mono_left _ along_le
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  change c = average (fun _ => c) N
  rw [average, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top _), one_mul]

theorem mean_le {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ n, u n ≤ c) : mean u ≤ c :=
  (mean_mono (v := fun _ => c) h).trans_eq (mean_const c)

theorem mean_add (u v : ℕ → ℝ≥0∞) :
    mean (fun n => u n + v n) = mean u + mean v := by
  apply tendsto_nhds_unique (tendsto_average _)
  apply ((tendsto_average u).add (tendsto_average v)).congr'
  refine .of_forall fun n => ?_
  simp only [average, Finset.sum_add_distrib, mul_add]

theorem mean_mul (c : ℝ≥0∞) (hc : c ≠ ∞) (u : ℕ → ℝ≥0∞) :
    mean (fun n => c * u n) = c * mean u := by
  apply tendsto_nhds_unique (tendsto_average _)
  apply (((ENNReal.continuous_const_mul hc).tendsto _).comp (tendsto_average u)).congr'
  refine .of_forall fun n => ?_
  simp only [Function.comp_apply, average, ← Finset.mul_sum]
  exact mul_left_comm _ _ _

theorem mean_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    mean (fun n => ∑ i ∈ s, u i n) = ∑ i ∈ s, mean (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, mean_add, ih]

private theorem tendsto_boundary (u : ℕ → ℝ≥0∞) (hu : ∀ n, u n ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * u n) along (𝓝 0) := by
  apply Tendsto.mono_left _ along_le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le)
  exact fun n => mul_le_of_le_one_right zero_le (hu n)

/-- Dropping the initial term preserves this mean on sequences in the probability interval. -/
theorem mean_shift (u : ℕ → ℝ≥0∞) (hu : ∀ n, u n ≤ 1) :
    mean (fun n => u (n + 1)) = mean u := by
  have ht := (tendsto_average u).add (tendsto_boundary u hu)
  have hs := (tendsto_average (fun n => u (n + 1))).add
    (tendsto_boundary (fun _ => u 0) (fun _ => hu 0))
  rw [add_zero] at hs ht
  apply tendsto_nhds_unique hs
  apply ht.congr'
  refine .of_forall fun n => ?_
  simp only [average, ← mul_add, ← Finset.sum_range_succ, Finset.sum_range_succ']

end KLP.Endpoint
