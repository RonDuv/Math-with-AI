import Power.Square

/-!
Repeated squaring makes the length of the walk a power of two. Positivity
at the identity permits padding an endpoint to the next length. Products
of endpoints therefore occur together at some later length.
-/

open scoped BigOperators
set_option autoImplicit false

namespace LiouvilleProblem

noncomputable section
variable {G : Type} [Group G] {μ : G →₀ ℝ}

/-- Law of a product of `2 ^ n` independent samples. -/
def dyadicLaw (μ : G →₀ ℝ) : ℕ → G →₀ ℝ
  | 0 => μ
  | n + 1 => squareLaw (dyadicLaw μ n)

theorem admissible_dyadicLaw (hμ : Admissible μ) (h1 : 0 < μ 1) (n : ℕ) :
    Admissible (dyadicLaw μ n) ∧ 0 < dyadicLaw μ n 1 := by
  induction n with
  | zero => exact ⟨hμ,h1⟩
  | succ n ih =>
    exact ⟨admissible_squareLaw ih.1 ih.2, squareLaw_pos ih.1 ih.2 ih.2⟩

theorem harmonic_dyadicLaw (μ : G →₀ ℝ) (f : G → ℝ)
    (hf : ∀ x, f x = ∑ s ∈ μ.support, μ s * f (x * s)) (n : ℕ) (x : G) :
    f x = ∑ s ∈ (dyadicLaw μ n).support, dyadicLaw μ n s * f (x * s) := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact harmonic_squareLaw _ f ih x

theorem dyadicLaw_pos_mono (hμ : Admissible μ) (h1 : 0 < μ 1)
    {n m : ℕ} (hnm : n ≤ m) {x : G} (hx : 0 < dyadicLaw μ n x) :
    0 < dyadicLaw μ m x := by
  induction m, hnm using Nat.le_induction with
  | base => exact hx
  | succ m _ ih =>
    obtain ⟨hm, hm1⟩ := admissible_dyadicLaw hμ h1 m
    exact squareLaw_pos hm hm1 ih

/-- Every element of the generated subgroup occurs after some dyadic number
of steps, with an exponent that can depend on the element. -/
theorem exists_dyadicLaw_pos (hμ : Admissible μ) (h1 : 0 < μ 1) (g : G) :
    ∃ n, 0 < dyadicLaw μ n g := by
  have hg : g ∈ Subgroup.closure (↑μ.support : Set G) := by
    rw [hμ.2.2.2]
    exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    exact ⟨0, lt_of_le_of_ne (hμ.1 x) (Finsupp.mem_support_iff.mp hx).symm⟩
  | one => exact ⟨0, h1⟩
  | mul x y _ _ ix iy =>
    obtain ⟨n, hn⟩ := ix
    obtain ⟨m, hm⟩ := iy
    refine ⟨max n m + 1, ?_⟩
    exact squareLaw_mul_pos (admissible_dyadicLaw hμ h1 (max n m)).1
      (dyadicLaw_pos_mono hμ h1 (le_max_left n m) hn)
      (dyadicLaw_pos_mono hμ h1 (le_max_right n m) hm)
  | inv x _ ix =>
    obtain ⟨n, hn⟩ := ix
    exact ⟨n, by rwa [(admissible_dyadicLaw hμ h1 n).1.2.2.1 x]⟩

/-- A common exponent works simultaneously on every prescribed finite set. -/
theorem exists_dyadicLaw_cover (hμ : Admissible μ) (h1 : 0 < μ 1) (F : Finset G) :
    ∃ n, ∀ g ∈ F, 0 < dyadicLaw μ n g := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨n, hn⟩ := exists_dyadicLaw_pos hμ h1 a
    obtain ⟨m, hm⟩ := ih
    refine ⟨max n m, fun g hg => ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact dyadicLaw_pos_mono hμ h1 (le_max_left n m) hn
    · exact dyadicLaw_pos_mono hμ h1 (le_max_right n m) (hm g hg)

/-- Enlarge the support to cover any finite set while retaining every
harmonic function, even one without a global bound. -/
theorem exists_covering_law (hμ : Admissible μ) (h1 : 0 < μ 1) (F : Finset G) :
    ∃ ρ : G →₀ ℝ, Admissible ρ ∧ (∀ g ∈ F, 0 < ρ g) ∧
      (∀ f : G → ℝ, (∀ x, f x = ∑ s ∈ μ.support, μ s * f (x * s)) →
        ∀ x, f x = ∑ s ∈ ρ.support, ρ s * f (x * s)) := by
  obtain ⟨n, hn⟩ := exists_dyadicLaw_cover hμ h1 F
  exact ⟨dyadicLaw μ n, (admissible_dyadicLaw hμ h1 n).1, hn,
    fun f hf => harmonic_dyadicLaw μ f hf n⟩

end
end LiouvilleProblem
