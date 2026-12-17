import KLP.Shell.Generation
import Mathlib.Basic.ENNReal.BigOperators

/-! Admissible finite laws from a wide symmetric positive window. -/
open Set Topology KLP.Haar
open scoped Pointwise QuotientGroup KLP.Haar.Borel ENNReal
set_option autoImplicit false
noncomputable section
namespace KLP.Shell
variable {d : ℕ}

def prob (w : G d → ℝ) (S : Finset (G d)) (g : G d) : ℝ≥0∞ :=
  ENNReal.ofReal (w g / ∑ h ∈ S, w h)

/-- Properties of restricting an ambient weight to its positive lattice support. -/
structure Restricted (Γ : Subgroup (G d)) (w : G d → ℝ) (S : Finset (G d)) : Prop where
  support : ∀ g, g ∈ S ↔ g ∈ Γ ∧ 0 < w g
  pos : 0 < ∑ g ∈ S, w g
  law : Law Γ S (prob w S)

theorem Restricted.weight {Γ : Subgroup (G d)} {w : G d → ℝ} {S : Finset (G d)}
    (h : Restricted Γ w S) {g : G d} (hg : g ∈ S) :
    (prob w S g).toReal = w g / ∑ t ∈ S, w t :=
  ENNReal.toReal_ofReal (div_nonneg ((h.support g).mp hg).2.le h.pos.le)

theorem of_support {Γ : Subgroup (G d)} {w : G d → ℝ} {S : Finset (G d)}
    (hs : ∀ g, g ∈ S ↔ g ∈ Γ ∧ 0 < w g) (hne : S.Nonempty)
    (hgen : (Γ : Set (G d)) ⊆ Subsemigroup.closure (↑S : Set (G d))) :
    Restricted Γ w S := by
  have hp : 0 < ∑ g ∈ S, w g :=
    Finset.sum_pos (fun g hg => ((hs g).mp hg).2) hne
  have hr (g : G d) (hg : g ∈ S) : 0 < w g / ∑ t ∈ S, w t :=
    div_pos ((hs g).mp hg).2 hp
  refine ⟨hs,hp, fun g hg => ENNReal.ofReal_pos.mpr (hr g hg), ?_, fun g => ⟨?_,fun hg => hgen hg⟩⟩
  · unfold prob
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g hg => (hr g hg).le), ← Finset.sum_div,
      div_self hp.ne', ENNReal.ofReal_one]
  · intro hg
    induction hg using Subsemigroup.closure_induction with
    | mem g hg => exact ((hs g).mp hg).1
    | mul _ _ _ _ ha hb => exact Γ.mul_mem ha hb


/-- One fixed compact set E suffices. A translate of E inside the positive
region of an inversion-symmetric, compactly supported weight guarantees
positive-word generation, regardless of how far the translate is from 1. -/
theorem exists_window [NeZero d] (Γ : Subgroup (G d)) [DiscreteTopology Γ]
    [CompactSpace (G d ⧸ Γ)] :
    ∃ E : Set (G d), IsCompact E ∧ ∀ w : G d → ℝ,
      (∀ x, w x⁻¹ = w x) →
      (∃ K : Set (G d), IsCompact K ∧ ∀ x, 0 < w x → x ∈ K) →
      (∃ a : G d, ∀ y ∈ E, 0 < w (a*y)) →
      ∃ S, Restricted Γ w S := by
  classical
  obtain ⟨F,hF,hgen⟩ := finite_generators Γ
  obtain ⟨L,hL,_,hr⟩ := compact_representatives Γ
  let T : Set (G d) := insert 1 (↑F : Set (G d))
  refine ⟨L⁻¹ * T, hL.inv.mul ((Finset.finite_toSet F).isCompact.insert _), ?_⟩
  rintro w hi ⟨K,hK,hkw⟩ ⟨a,ha⟩
  have hfin : {x : G d | x ∈ Γ ∧ 0 < w x}.Finite :=
    (compact_inter_finite Γ hK).subset fun x hx => ⟨hkw x hx.2, hx.1⟩
  let S := hfin.toFinset
  have hs (x : G d) : x ∈ S ↔ x ∈ Γ ∧ 0 < w x := Set.Finite.mem_toFinset _
  obtain ⟨g,hg,hgL⟩ := hr a
  have hpos (t : G d) (ht : t ∈ T) : 0 < w (g*t) := by
    have hL' : (g⁻¹ * a)⁻¹ ∈ L⁻¹ := by simpa only [mem_inv, inv_inv] using hgL
    have ht' := ha _ (Set.mem_mul.mpr ⟨_,hL',_,ht,rfl⟩)
    simpa [mul_assoc] using ht'
  have hgi : g⁻¹ ∈ S := by
    refine (hs _).mpr ⟨Γ.inv_mem hg, ?_⟩
    rw [hi]
    simpa using hpos 1 (mem_insert ..)
  refine ⟨S, of_support hs ⟨_,hgi⟩ (hgen _ ?_)⟩
  intro x hx
  have hgs : g*x ∈ S :=
    (hs _).mpr ⟨Γ.mul_mem hg (hF hx), hpos _ (mem_insert_of_mem _ hx)⟩
  have hprod : g⁻¹ * (g*x) ∈ Subsemigroup.closure (↑S : Set (G d)) :=
    Subsemigroup.mul_mem _ (Subsemigroup.subset_closure hgi) (Subsemigroup.subset_closure hgs)
  simpa using hprod

end KLP.Shell
