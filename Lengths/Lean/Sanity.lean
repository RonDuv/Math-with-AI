import Problem
set_option autoImplicit false
namespace Lengths
variable {X : Type} [MetricSpace X] {G : Subgroup (Iso X)}

example (h : Nonarithmetic G) (c : ℝ) (hc : 0 < c) :
    ∃ g ∈ G, Hyperbolic g ∧ ∀ k : ℤ, translation g ≠ (k : ℝ) * c := h c hc

example (h : Nonelementary G) :
    ∃ g ∈ G, ∃ h' ∈ G, ∃ α β : ℝ → X, Axis g α ∧ Axis h' β ∧ Independent α β := h

theorem refute (h₁ : CompleteSpace X) (h₂ : SimplyConnectedSpace X) (hp : Pinched X)
    (hd : DiscreteAction G) (hn : Nonelementary G) (c : ℝ) (hc : 0 < c)
    (hall : ∀ g ∈ G, Hyperbolic g → ∃ k : ℤ, translation g = (k : ℝ) * c) :
    ¬ Question := by
  intro q
  obtain ⟨g, hg, h, hmiss⟩ := q X h₁ h₂ hp G hd hn c hc
  obtain ⟨k, hk⟩ := hall g hg h
  exact hmiss k hk

end Lengths

example : Prop := Lengths.Question
