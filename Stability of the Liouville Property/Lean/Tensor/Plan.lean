import Tensor.Packet

/-! Sufficient inequalities for the induction. The test in category 2i+1
is the transition from complete level i to the new level i+1. -/
open scoped BigOperators
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

def delta (i : ℕ) : ℝ := 1/(2^(i+10):ℝ)

/-- Product of completed dimensions strictly before level i. -/
def oldDim (t : ℕ → Test) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ h ∈ Finset.range i, finrank F (t h).V * (m h)^3

/-- Crude size of the set of linear operators on a binary vector space. -/
def opBound (n : ℕ) : ℕ := (2^n)^(2^n)

def testRate {C : ℕ → Alphabet} (d : Geometry C) (i : ℕ) :=
  (1 - d.η (2*i+1))*d.γ (2*i+1)

structure Plan where
  t : ℕ → Test
  m : ℕ → ℕ
  m_pos : ∀ i, 0 < m i
  j : ℕ → ℕ
  τ : ∀ i, Torus (delta i/4)
  C : ℕ → Alphabet
  C_pad : ∀ i, C (2*i) = padAlphabet (τ i)
  C_test : ∀ i, C (2*i+1) = testAlphabet (t (i+1)) (Fin (j i + 1))
  d : Geometry C
  slow : ℕ → ℝ
  fast : ℕ → ℝ
  slow_pos : ∀ i, 0 < slow i
  slow_zero : slow 0 = 1
  fast_ge : ∀ i, slow (i+1) ≤ fast i
  fast_small : ∀ i, fast i * ((i:ℝ)+1) ≤ 1
  sparse_ops : ∀ i, opBound (oldDim t m i) * opBound (finrank F (t i).V) ≤ d.N i
  sparse_walk : ∀ i, (τ i).P ≤ d.N i
  pad_loss : ∀ i, d.η (2*i) ≤ delta i / 4
  pad_speed : ∀ i, slow i ≤ d.γ (2*i) / 2
  pad_collisions : ∀ i, 2*(8/(m i:ℝ)^3)*(d.γ (2*i) / d.γ (2*i+1)) ≤ delta i
  test_pos : ∀ i, 0 < testRate d i
  test_speed : ∀ i, d.γ (2*i+1) ≤ slow (i+1) + testRate d i
  test_loss : ∀ i, (d.γ (2*i+1) - testRate d i) / slow (i+1) ≤ delta (i+1)
  test_tail : ∀ i, 2*(1/((t (i+1)).L:ℝ))*(testRate d i/slow (i+1)) ≤ 2*delta (i+1)
  test_small : ∀ i, fast i * ((oldDim t m (i+1):ℝ)*(t (i+1)).r) ≤ delta (i+1)
  future : ∀ i, 2*d.γ (2*(i+1)) / fast i ≤ 2*delta (i+1)
  budget : ∀ i, ∃ k D : ℕ, 0 < k ∧ 0 < D ∧
    1 ≤ (k:ℝ)*(t (i+1)).p*delta (i+1) ∧
    1 + 2*(1/testRate d i) ≤ delta (i+1)*D ∧
    ((t (i+1)).L:ℝ)^2 ≤ delta (i+1)*((j i:ℝ)+1) ∧
    k*D + ((t (i+1)).L+1+(i+1+10)) + 1 ≤ finrank F (t i).V * (m i)^3

end LiouvilleProblem.Tensor
