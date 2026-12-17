import IET35.TowerMin
import IET35.Means
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! Finite averaging under a finitely additive probability, followed by the window argument. -/

set_option autoImplicit false
noncomputable section
namespace IET35.Tower
open Finset
open scoped Classical

/-- A pointwise bound on the number of memberships yields a set of no more than
the average mass. Only the finite partition by membership patterns is used. -/
theorem choose_small_set {ι : Type*} [Fintype ι] [Nonempty ι] (μ : Mean)
    (A : ι → Set Point) (p : ℝ)
    (h : ∀ x, (∑ i : ι, if x ∈ A i then (1 : ℝ) else 0) ≤
      Fintype.card ι * p) :
    ∃ i, μ (A i) ≤ p := by
  let pat : Point → ι → Bool := fun x i => decide (x ∈ A i)
  let cell : (ι → Bool) → Set Point := fun v => {x | pat x = v}
  have hd : ∀ v w, v ≠ w → Disjoint (cell v) (cell w) := by
    intro v w hne
    exact Set.disjoint_left.mpr fun _ hv hw => hne (Eq.trans (Eq.symm hv) hw)
  have htotal : (∑ v, μ (cell v)) = 1 := by
    rw [← μ.iUnion cell hd, Set.eq_univ_of_forall (fun x =>
      Set.mem_iUnion.mpr ⟨pat x, rfl⟩), μ.univ]
  have hmass (i : ι) : μ (A i) = ∑ v, (if v i then (1 : ℝ) else 0) * μ (cell v) := by
    let select := fun v => if v i then cell v else ∅
    have he : A i = ⋃ v, select v := by
      ext x
      constructor
      · intro hx
        apply Set.mem_iUnion.mpr
        exact ⟨pat x, by simp [select, pat, cell, hx]⟩
      · intro hx
        obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
        have hv' : v i = true := by
          by_contra hn
          simp [select, hn] at hv
        have heq : pat x = v := by simpa [select, hv', cell] using hv
        rw [← heq] at hv'
        simpa [pat] using hv'
    rw [he, μ.iUnion select]
    · apply sum_congr rfl
      intro v _
      unfold select
      split <;> simp
    · intro v w hne
      exact (hd v w hne).mono (by unfold select; split <;> simp)
        (by unfold select; split <;> simp)
  have havg : (∑ i, μ (A i)) ≤ Fintype.card ι * p := by
    simp_rw [hmass]
    rw [sum_comm]
    calc
      _ ≤ ∑ v, (Fintype.card ι * p) * μ (cell v) := by
        apply sum_le_sum
        intro v _
        rw [← sum_mul]
        by_cases hv : (cell v).Nonempty
        · obtain ⟨x, hx⟩ := hv
          apply mul_le_mul_of_nonneg_right _ (μ.nonneg _)
          rw [← (show pat x = v from hx)]
          simpa [pat] using h x
        · rw [Set.not_nonempty_iff_eq_empty.mp hv]
          simp
      _ = _ := by rw [← mul_sum, htotal, mul_one]
  by_contra! hn
  have hlt : (∑ _i : ι, p) < ∑ i, μ (A i) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => hn i
  simp only [sum_const, card_univ, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge havg) hlt

variable {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]

/-- A common owner for all points with disagreement probability at most 2/(L+1). -/
theorem choose_owner (μ : Mean) (f : Point → Point) (w : Point → ℕ → β)
    (hw : ∀ x j, w (f x) j = w x (j+1)) (L : ℕ) :
    ∃ e : Rank (Label β L),
      μ {x | owner L e (w x) ≠ owner L e (w (f x))} ≤ 2 / ((L+1 : ℕ) : ℝ) := by
  let _ : Nonempty (Rank (Label β L)) := ⟨Fintype.equivFin _⟩
  apply choose_small_set μ
    (fun e => {x | owner L e (w x) ≠ owner L e (w (f x))})
  intro x
  have he : w (f x) = fun j => w x (j+1) := funext (hw x)
  simp only [Set.mem_ofPred_eq, he]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < ((L+1 : ℕ) : ℝ)), mul_comm,
    mul_comm _ (2 : ℝ)]
  exact owner_disagreement L (w x)

end IET35.Tower
