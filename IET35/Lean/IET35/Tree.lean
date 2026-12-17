import IET35.TreeBounds
import IET35.TreeJoin

/-! Assemble the balanced commutator tree and avoid the centralizer of the
prescribed abstract word. No disjointness assumption on the parts is needed. -/

set_option autoImplicit false
noncomputable section
namespace IET35
open Finset
open scoped Classical
theorem combine {ρ : Action} {μ : Mean} (hi : Invariant μ ρ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ N : ℕ, N = 2^((t+1)^4 - t^2) →
      ∀ u : Word, u ≠ 1 →
      ∀ (E : Fin (t^4) → Set Point) (H : Fin (t^4) → Finset Word),
        (∀ i, 2^(N/2) ≤ (H i).card ∧ ∀ h ∈ H i, wl h ≤ 2*N ∧
          (∀ x ∈ E i, ρ h x = x) ∧
          ∀ j, μ (E j \ (ρ h ⁻¹' E j)) ≤ 1/(t:ℝ)^24) →
        ∃ h : Word, ¬ Commute h u ∧ wl h ≤ t^12*N ∧
          μ ((⋃ i, E i) ∩ mov ρ h) ≤ 1/(t:ℝ)^8 := by
  refine ⟨4, ?_⟩
  intro t ht N hN u hu E H hH
  have ht0 : 0 < t := by omega
  have hk : 0 < t^4 := by positivity
  let _ : Nonempty (Fin (t^4)) := ⟨⟨0, hk⟩⟩
  obtain ⟨d, hd1, hd2⟩ := Tree.depth_exists hk
  obtain ⟨hR, hm⟩ := Tree.choice_margin ht hN hd2
  have hl := Tree.length_margin ht hd2 N
  have he : 0 ≤ 1/(t:ℝ)^24 := by positivity
  obtain ⟨A, ha, hA⟩ := Tree.options (E := E) hi he hR H hH d hl hm
    univ (by simpa using hd1)
  obtain ⟨h, hh, hnc⟩ := Tree.avoid_commuting hR (fun x hx => (hA x hx).size.trans hl)
    (Tree.many_remaining hm ha) hu
  refine ⟨h, hnc, (hA h hh).size.trans hl, ?_⟩
  have hsub : ((⋃ i, E i) ∩ mov ρ h) ⊆ ⋃ i, E i ∩ mov ρ h := by
    rintro x ⟨hx, hm'⟩
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hx, hm'⟩
  refine (μ.mono hsub).trans ((μ.iUnion_le (fun i => E i ∩ mov ρ h)).trans ?_)
  calc
    _ ≤ ∑ _i : Fin (t^4), (4:ℝ)^d * (1/(t:ℝ)^24) :=
      sum_le_sum fun i _ => (hA h hh).fixes i (mem_univ _)
    _ = ((t^4 : ℕ) : ℝ) * ((4:ℝ)^d * (1/(t:ℝ)^24)) := by simp
    _ ≤ _ := Tree.mass_margin ht hd2

end IET35
