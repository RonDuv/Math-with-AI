import Problem

set_option autoImplicit false
namespace IET35

/-- No point of [0,1) can escape the finite partition. -/
theorem covered (a : ℕ → ℝ) (x : Point) (ha : a 0 = 0) (n : ℕ)
    (hn : x.val < a n) :
    ∃ i : ℕ, i < n ∧ a i ≤ x.val ∧ x.val < a (i+1) := by
  induction n with
  | zero =>
    rw [ha] at hn
    exact False.elim ((not_lt_of_ge x.property.1) hn)
  | succ n ih =>
    by_cases h : x.val < a n
    · obtain ⟨i, hi, hl, hr⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hl, hr⟩
    · exact ⟨n, Nat.lt_succ_self n, le_of_not_gt h, hn⟩

example (f g : Equiv.Perm Point) (x : Point) : (f * g) x = f (g x) :=
  Equiv.Perm.mul_apply f g x

example (p : Bool → Equiv.Perm Point) (i : Bool) :
    evaluate p (FreeGroup.of i) = p i := by
  simp [evaluate]

/-- The relation may depend on the pair but must hold as a permutation. -/
theorem negative_iff : (¬ Question) ↔
    ∀ p : Bool → Equiv.Perm Point, (∀ i, IsIET (p i)) →
      ∃ w : FreeGroup Bool, w ≠ 1 ∧ evaluate p w = 1 := by
  classical
  constructor
  · intro no p hp
    by_contra hn
    apply no
    refine ⟨p, hp, ?_⟩
    intro x y hxy
    have h : x * y⁻¹ = 1 := by
      by_contra hne
      exact hn ⟨x * y⁻¹, hne, by rw [map_mul, map_inv, hxy, mul_inv_cancel]⟩
    calc
      x = x * y⁻¹ * y := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = y := by rw [h, one_mul]
  · intro allPairs yes
    obtain ⟨p, hp, hi⟩ := yes
    obtain ⟨w, hw, he⟩ := allPairs p hp
    exact hw (hi (he.trans (map_one (evaluate p)).symm))

end IET35
