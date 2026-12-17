import IET35.TowerDefs
import Mathlib.Data.Fin.Tuple.Basic

/-! Group small label classes after removing those with disproportionately many cuts. -/
set_option autoImplicit false
noncomputable section
namespace IET35.Tower
open Finset

variable {α : Type*} [DecidableEq α]

theorem mul_fsum (s : Finset α) (c : ℝ) (f : α → ℝ) :
    c * (∑ a ∈ s, f a) = ∑ a ∈ s, c * f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, mul_add, ih]

private theorem one_bin (s : Finset α) (m : α → ℝ) {p : ℝ} (hp : 0 < p)
    (hsmall : ∀ a ∈ s, m a ≤ p) (hsum : p ≤ ∑ a ∈ s, m a) :
    ∃ r ⊆ s, p ≤ (∑ a ∈ r, m a) ∧ (∑ a ∈ r, m a) ≤ 2*p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty] at hsum
    exact False.elim (hp.not_ge hsum)
  | @insert a s ha ih =>
    by_cases h : p ≤ ∑ b ∈ s, m b
    · obtain ⟨r, hr, h1, h2⟩ := ih (fun b hb => hsmall b (mem_insert_of_mem hb)) h
      exact ⟨r, hr.trans (subset_insert ..), h1, h2⟩
    · refine ⟨_, Subset.rfl, hsum, ?_⟩
      rw [sum_insert ha]
      linarith [hsmall a (mem_insert_self a s)]

private theorem many_bins (k : ℕ) (s : Finset α) (m : α → ℝ) {p : ℝ} (hp : 0 < p)
    (hsmall : ∀ a ∈ s, m a ≤ p) (hsum : 2 * (k : ℝ) * p ≤ ∑ a ∈ s, m a) :
    ∃ F : Fin k → Finset α,
      (∀ i, F i ⊆ s) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      ∀ i, p ≤ (∑ a ∈ F i, m a) ∧ (∑ a ∈ F i, m a) ≤ 2*p := by
  induction k generalizing s with
  | zero => exact ⟨fun _ => ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hsum
    have htotal : p ≤ ∑ a ∈ s, m a := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨r, hr, hr1, hr2⟩ := one_bin s m hp hsmall htotal
    have hrest : 2 * (k : ℝ) * p ≤ ∑ a ∈ s \ r, m a := by
      have hsplit := sum_sdiff hr (f := m)
      linarith
    obtain ⟨G, hG, hdis, hmass⟩ := ih (s \ r)
      (fun a ha => hsmall a (mem_sdiff.mp ha).1) hrest
    have hd : ∀ i, Disjoint r (G i) := by
      intro i
      exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hG i hy)).2 hx
    refine ⟨Fin.cons r G, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hr
      | succ i =>
        rw [Fin.cons_succ]
        exact fun x hx => (mem_sdiff.mp (hG i hx)).1
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact False.elim (hij rfl)
      · simpa only [Fin.cons_zero, Fin.cons_succ] using hd _
      · simpa only [Fin.cons_zero, Fin.cons_succ] using (hd _).symm
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hdis _ _ (fun h => hij (congrArg Fin.succ h))
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hr1, hr2⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact hmass i

/-- A mass reserve of 1/10 suffices to form k bins and bound the charge of each bin. -/
theorem charge_bins (k : ℕ) (s : Finset α) (m z : α → ℝ) {p Z : ℝ}
    (hp : 0 < p) (hZ : 0 < Z)
    (hsmall : ∀ a ∈ s, m a ≤ p) (hreserve : 1/10 ≤ ∑ a ∈ s, m a)
    (hz : ∀ a, 0 ≤ z a) (hcharge : (∑ a ∈ s, z a) ≤ Z)
    (hsize : 2 * (k : ℝ) * p ≤ 1/20) :
    ∃ F : Fin k → Finset α,
      (∀ i, F i ⊆ s) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      ∀ i, p ≤ (∑ a ∈ F i, m a) ∧ (∑ a ∈ F i, z a) ≤ 40*Z*p := by
  let good := s.filter fun a => z a ≤ 20*Z*m a
  have hgs : good ⊆ s := filter_subset ..
  have hbad : (∑ a ∈ s \ good, m a) ≤ 1/20 := by
    have h1 : 20 * Z * (∑ a ∈ s \ good, m a) ≤ Z := by
      rw [mul_fsum]
      refine le_trans (b := ∑ a ∈ s \ good, z a) (sum_le_sum ?_) ?_
      · intro a ha
        by_contra! h
        exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h.le⟩)
      · exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun a _ _ => hz a)).trans hcharge
    apply le_of_mul_le_mul_left _ (show 0 < 20*Z by positivity)
    linarith
  have htotal : 2 * (k : ℝ) * p ≤ ∑ a ∈ good, m a := by
    have hsplit := sum_sdiff hgs (f := m)
    linarith
  obtain ⟨F, hF, hdis, hmass⟩ := many_bins k good m hp
    (fun a ha => hsmall a (hgs ha)) htotal
  refine ⟨F, fun i => (hF i).trans hgs, hdis, fun i => ⟨(hmass i).1, ?_⟩⟩
  calc
    _ ≤ ∑ a ∈ F i, 20*Z*m a := sum_le_sum fun a ha => (mem_filter.mp (hF i ha)).2
    _ = 20*Z * (∑ a ∈ F i, m a) := by rw [mul_fsum]
    _ ≤ 20*Z * (2*p) := mul_le_mul_of_nonneg_left (hmass i).2 (by positivity)
    _ = 40*Z*p := by ring

end IET35.Tower
