import Mathlib.Analysis.SpecificLimits.Basic

/-! Data for a family of ordered intervals. Degenerate intervals are allowed. -/
namespace OrderT

structure Slots {A : Type} [LinearOrder A] (e : A) (s : Fin 4 → Equiv.Perm A) where
  x : A → ℝ
  l : A → ℝ
  d : A → ℕ
  x_nonneg : ∀ q, 0 ≤ x q
  l_nonneg : ∀ q, 0 ≤ l q
  right_le : ∀ q, x q + l q ≤ 1
  ordered : ∀ {q p}, q < p → x q + l q ≤ x p
  dense : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ δ : ℝ, 0 < δ →
    ∃ q : A, ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ |x q + l q * u - t| < δ
  l_base : 0 < l e
  d_base : d e = 0
  move : ∀ i q, d (s i q) ≤ d q + 1 ∧ d q ≤ d (s i q) + 1
  reach : ∀ n, ∃ j : ℕ, d ((s 0 ^ j) e) = n
  small : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ q, N ≤ d q → l q ≤ δ
  ratio : ∀ i q, l (s i q) ≤ 16 * l q ∧ l q ≤ 16 * l (s i q)
  gap : ∀ i {q p}, q < p →
    x (s i p) - (x (s i q) + l (s i q)) ≤ 16 * (x p - (x q + l q)) ∧
    x p - (x q + l q) ≤ 16 * (x (s i p) - (x (s i q) + l (s i q)))

end OrderT
