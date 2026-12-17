import IET35.Base

set_option autoImplicit false
noncomputable section
namespace IET35
open scoped Classical

def FineGrid (μ : Mean) (ρ : Action) (u : Word) (t : ℕ) : Prop :=
  ∃ (g : Finset Point) (c : Point → Fin (5 * t^16 + 1)) (S₀ : Set Point),
    g.card ≤ 5 * t^16 ∧ OnCells g c ∧ S₀ ⊆ mov ρ u ∧
    (1 : ℝ) / 10 ≤ μ S₀ ∧
    (∀ x ∈ S₀, ρ u x ∈ S₀) ∧
    ∀ x ∈ S₀, μ {y | c y = c x} ≤ 2 / (t : ℝ)^16

def TowerOut (μ : Mean) (ρ : Action) (B : Book ρ) (u : Word)
    (W₀ : Finset Word) (C' N t : ℕ) : Prop :=
  ∃ (s : Finset Point) (E : Fin (t^4) → Set Point)
    (W : Fin (t^4) → Finset Word),
    s.card ≤ N / t^5 ∧
    (∀ i, CutsSet s (E i)) ∧
    (∀ i, E i ⊆ mov ρ u) ∧
    (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
    1 / (100 * (t : ℝ)) ≤ μ (⋃ i, E i) ∧
    μ ((⋃ i, E i) \ (ρ u ⁻¹' (⋃ i, E i))) ≤ 1 / (t : ℝ)^4 ∧
    ∀ i, W i ⊆ W₀ ∧ 2^(N-1) ≤ (W i).card ∧
      ∀ w ∈ W i,
        ((B.cuts w).filter fun x => x ∈ E i).card ≤ C' * N / t^5 ∧
        ((B.cuts w).filter fun x => x ∈ ⋃ j, E j).card ≤ C' * N / t

end IET35
