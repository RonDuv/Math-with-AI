import IET35.Grid
import IET35.Tower
import IET35.Entropy

/-!
Apply the counting argument to the private parts of the almost invariant set.
The choices of words for the different parts need not come from the same fiber.
-/
set_option autoImplicit false
namespace IET35

theorem parts {ρ : Action} {μ : Mean} (B : Book ρ) (hi : Invariant μ ρ) (hg : Gap μ ρ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ N : ℕ, N = 2^((t+1)^4 - t^2) →
      ∀ u : Word, u ≠ 1 → wl u ≤ 2^(t^4) →
      ∃ (E : Fin (t^4) → Set Point) (H : Fin (t^4) → Finset Word),
        (⋃ i, E i) ⊆ mov ρ u ∧
        1/(100*(t:ℝ)) ≤ μ (⋃ i, E i) ∧
        μ ((⋃ i, E i) \ (ρ u ⁻¹' (⋃ i, E i))) ≤ 1/(t:ℝ)^4 ∧
        ∀ i, 2^(N/2) ≤ (H i).card ∧ ∀ h ∈ H i, wl h ≤ 2*N ∧
          (∀ x ∈ E i, ρ h x = x) ∧ ∀ j, μ (E j \ (ρ h ⁻¹' E j)) ≤ 1/(t:ℝ)^24 := by
  obtain ⟨C, a, ha⟩ := tower_select B
  obtain ⟨b, hb⟩ := entropy ρ B C
  refine ⟨a+b+1, ?_⟩
  intro t ht N hN u hu hw
  have gf := fine_grid B hi hg hu (show 0 < t by omega)
  obtain ⟨W₀, hcount, hlen⟩ := many_words N
  obtain ⟨s, E, W, hs, hE, hsub, hd, hm, hbd, hW⟩ :=
    ha t (by omega) N hN μ hi u hw gf W₀ hcount hlen
  have he := hb t (by omega) N (t^4) hN rfl μ hi E s hs hE hd
  choose H hH using fun i => he i (W i) (hW i).2.1
    (fun w h => hlen w ((hW i).1 h))
    (fun w h => ((hW i).2.2 w h).1) (fun w h => ((hW i).2.2 w h).2)
  exact ⟨E, H, Set.iUnion_subset hsub, hm, hbd, hH⟩

end IET35
