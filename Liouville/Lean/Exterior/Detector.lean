import Exterior.Rows
import RankTest.Averages

/-! # Ordinary alphabet interface for the scalar sampling construction -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Exterior

open Matrix Polynomial
open LiouvilleProblem.RankTest

def product {A ι k : Type} [Field k] [Fintype ι] [LinearOrder ι]
    (g : A → Matrix ι ι k[X]) {n : ℕ} (x : Fin n → A) : Matrix ι ι k[X] :=
  (List.ofFn (g ∘ x)).prod

def maxDeg {ι k : Type} [Field k] [Fintype ι] (G : Matrix ι ι k[X]) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => (G i j).natDegree

def badDegree {A ι k : Type} [Field k] [Fintype ι] [LinearOrder ι]
    (g : A → Matrix ι ι k[X]) {n : ℕ} (x : Fin n → A) : ℝ :=
  if 1 < maxDeg (product g x) ∨ 1 < maxDeg (List.ofFn (g ∘ x)).reverse.prod then 1 else 0

/-- Finite ordinary alphabet, with degree estimates at scale N and horizon T. -/
structure Detector (N T : ℕ) where
  A : Type
  [alphabet : Fintype A]
  ι : Type
  [indexing : Fintype ι]
  [order : LinearOrder ι]
  k : Type
  [field : Field k]
  [finiteK : Fintype k]
  [algebra : Algebra F k]
  g : A → Matrix ι ι k[X]
  sq : ∀ a, g a * g a = 1
  minors : ∀ a s t, (compound (g a) s t).natDegree ≤ 1
  P : A → ℝ
  Q : A → ℝ
  posP : ∀ a, 0 < P a
  posQ : ∀ a, 0 < Q a
  normP : ∑ a, P a = 1
  normQ : ∑ a, Q a = 1
  ratP : ∀ a, ∃ r : ℚ, (r : ℝ) = P a
  ratQ : ∀ a, ∃ r : ℚ, (r : ℝ) = Q a
  leP : ∀ a, P a ≤ 4 * Q a
  leQ : ∀ a, Q a ≤ 4 * P a
  badP : ∀ n : ℕ, n ≤ 2*T → avg P n (badDegree g) ≤ (N : ℝ)⁻¹ ^ 10
  largeQ : ∀ n : ℕ, T ≤ 2*n → n ≤ 2*T →
    (T : ℝ) ≤ 512 * N * avg Q n (fun x => (maxDeg (product g x) : ℝ))

attribute [instance] Detector.alphabet Detector.indexing Detector.order Detector.field
  Detector.finiteK Detector.algebra

end LiouvilleProblem.Exterior
