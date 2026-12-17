import IET35.TowerAverage
import IET35.TowerCuts
import IET35.TowerDefs

/-! A coloring of small boundary on the interval. Only labels attained on the
specified invariant subset are promised to have small classes. -/
set_option autoImplicit false
noncomputable section
namespace IET35.Tower
open Finset
open scoped Classical

variable {ρ : Action} {μ : Mean} {u : Word} {t : ℕ}

private theorem owner_bounds (ht : 40 ≤ t) :
    2 / (((t^6)+1 : ℕ) : ℝ) ≤ 1/(t:ℝ)^4 ∧
    ((t^6 : ℕ) : ℝ) * (2/(t:ℝ)^16) ≤ 1/(t:ℝ)^5 := by
  have h2 : 2 ≤ (t:ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
  have h1 : 1 ≤ (t:ℝ) := by linarith
  have ht0 : 0 < (t:ℝ) := by linarith
  have hsq : 2 ≤ (t:ℝ)^2 := h2.trans (le_self_pow₀ h1 (by decide))
  have h5 : 2 ≤ (t:ℝ)^5 := h2.trans (le_self_pow₀ h1 (by decide))
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (t:ℝ)^2 * (t:ℝ)^4 := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ _ := by ring_nf; linarith
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (t:ℝ)^6 * (t:ℝ)^5 * (t:ℝ)^5 := by gcongr
      _ = _ := by ring

private theorem pow_in {S : Set Point} (h : ∀ x ∈ S, ρ u x ∈ S) (j : ℕ)
    {x : Point} (hx : x ∈ S) : ρ (u^j) x ∈ S := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply]
    exact h _ ih

/-- A finite set of small labels covers mass at least 1/10. The label on a point
is determined on a common bounded cut list, and changes rarely under u. -/
theorem exists_labels (B : Book ρ) (hi : Invariant μ ρ)
    (ht : 40 ≤ t) (hC : B.C ≤ t) (hu : wl u ≤ 2^(t^4)) (hgrid : FineGrid μ ρ u t) :
    ∃ (α : Type) (s : Finset Point) (F : Point → α) (T : Finset α),
      s.card ≤ (2 : ℕ)^((t+1)^4-t^2) / t^5 ∧
      CutsSet s (mov ρ u) ∧ OnCells s F ∧
      μ {x | F x ≠ F (ρ u x)} ≤ 1/(t:ℝ)^4 ∧
      1/10 ≤ μ {x | x ∈ mov ρ u ∧ F x ∈ T} ∧
      ∀ a ∈ T, μ {x | F x = a} ≤ 1/(t:ℝ)^5 := by
  obtain ⟨g, c, S, hg, hgc, hSm, hS, hstab, hmass⟩ := hgrid
  let L := t^6
  have hL : 0 < L := Nat.pow_pos (by omega)
  let w := fun (x : Point) (j : ℕ) => c (ρ (u^j) x)
  have hw : ∀ x j, w (ρ u x) j = w x (j+1) := by
    intro x j
    unfold w
    rw [pow_succ u j, map_mul, Equiv.Perm.mul_apply]
  obtain ⟨e, he⟩ := choose_owner μ (ρ u) w hw L
  let F := fun x => owner L e (w x)
  let T := univ.filter fun a => ∃ x ∈ S, F x = a
  refine ⟨_, windowCuts B u g L, F, T, window_budget B u ht hC hu hg,
    window_mov B u g L, ?_, he.trans (owner_bounds ht).1, ?_, ?_⟩
  · intro x y h
    exact owner_congr e (window_on B u hgc h)
  · refine hS.trans (μ.mono ?_)
    intro x hx
    exact ⟨hSm hx, mem_filter.mpr ⟨mem_univ _, x, hx, rfl⟩⟩
  · intro a ha
    obtain ⟨x, hx, hxa⟩ := (mem_filter.mp ha).2
    have hcell : μ {y | c y = a.1} ≤ 2/(t:ℝ)^16 := by
      obtain ⟨j, _, hj⟩ := owner_occurs hL e (w x)
      change c (ρ (u^j) x) = (F x).1 at hj
      rw [hxa] at hj
      rw [← hj]
      exact hmass _ (pow_in hstab j hx)
    let A := {y | c y = a.1}
    have hsub : {y | F y = a} ⊆ ⋃ j ∈ range L, (ρ (u^j)) ⁻¹' A := by
      intro y hy
      obtain ⟨j, hj, heq⟩ := owner_occurs hL e (w y)
      change c (ρ (u^j) y) = (F y).1 at heq
      rw [show F y = a from hy] at heq
      exact Set.mem_iUnion₂.mpr ⟨j, mem_range.mpr hj, heq⟩
    refine (μ.mono hsub).trans ((μ.biUnion_le (range L)
      (fun j => (ρ (u^j)) ⁻¹' A)).trans ?_)
    calc
      _ ≤ ∑ _j ∈ range L, 2/(t:ℝ)^16 := by
        apply sum_le_sum
        intro j _
        rw [hi]
        exact hcell
      _ = (L : ℝ) * (2/(t:ℝ)^16) := by simp
      _ ≤ _ := (owner_bounds ht).2

end IET35.Tower
