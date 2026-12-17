import Exterior.Cycles

/-! Cycle choices per category. Allocate positions before choosing its rate. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Schedule

def tip (B : Alphabet) (offset gap : ℕ) : ℕ :=
  2*offset + 10*gap*(Fintype.card (B.A × Bool)+1)

structure Tile (ε : ℝ) where
  B : Alphabet
  offset : ℕ
  gap : ℕ
  γ : ℝ
  len : B.A × Bool → ℕ
  gap_pos : 0 < gap
  pos : 0 < γ
  long : ∀ a, 10*gap ≤ len a
  even : ∀ a, Even (len a)
  μ : ∀ a, 1/(len (a,false) : ℝ) + 1/(len (a,true) : ℝ) = ε * γ * B.P a / 2
  ν : ∀ a, (1/8)/(len (a,false) : ℝ) + 8/(len (a,true) : ℝ) = ε * γ * B.Q a / 2

variable {ε : ℝ}

def Tile.ℓ (z : Tile ε) := tip z.B z.offset z.gap

def Tile.η (z : Tile ε) : ℝ := 4*ε*z.ℓ*z.γ

def Tile.cost (z : Tile ε) := ∑ a : z.B.A × Bool, z.len a

structure Spaced (f : ℕ → Tile ε) (N : ℕ → ℕ) : Prop where
  shrink : ∀ c, (f (c+1)).γ ≤ (f c).γ/2
  follows : ∀ c, (f c).ℓ ≤ (f (c+1)).offset
  far : ∀ i c, 2*i < c → N i ≤ (f c).gap
  min : ∀ i, i+1 ≤ N i
  grow : ∀ i, 2*N i < N (i+1)
  small : ∀ i, ((f (2*i)).ℓ + 1 + ∑ c ∈ Finset.range (2*i+1), (f c).cost)^4 ≤ N i

end LiouvilleProblem.Tensor.Schedule
