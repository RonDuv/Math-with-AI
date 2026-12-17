import Schedule.Tile
import Tensor.Plan
import Exterior.GoodTest

/-! Numerical data fixed before assigning matrices to the test tables. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Schedule
open RankTest Module

def dim (t : Test) := finrank F t.V

theorem dim_pos (t : Test) : 0 < dim t := by
  let : Nontrivial t.V := ⟨t.v,0,t.v_ne⟩
  exact finrank_pos

def Start : Test where
  A := Unit
  V := F
  g _ := 1
  sq _ := one_mul _
  v := 1
  v_ne := one_ne_zero
  P _ := 1
  Q _ := 1
  posP _ := zero_lt_one
  posQ _ := zero_lt_one
  normP := by simp
  normQ := by simp
  ratP _ := ⟨1, by simp⟩
  ratQ _ := ⟨1, by simp⟩
  leP _ := by norm_num
  leQ _ := by norm_num
  L := 1
  posL := one_pos

theorem dim_start : dim Start = 1 := finrank_self F

def RatReal (x : ℝ) := ∃ q : ℚ, (q:ℝ) = x

namespace RatReal
variable {x y : ℝ}
theorem mul (h : RatReal x) (h' : RatReal y) : RatReal (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := h'
  exact ⟨_,Rat.cast_mul a b⟩

theorem div (h : RatReal x) (h' : RatReal y) : RatReal (x/y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := h'
  exact ⟨_,Rat.cast_div a b⟩

theorem pow (h : RatReal x) (n : ℕ) : RatReal (x^n) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,Rat.cast_pow a n⟩

theorem of_nat (n : ℕ) : RatReal n := ⟨n,by simp⟩
end RatReal

theorem delta_p (i : ℕ) : 0 < delta i := by unfold delta; positivity
theorem delta_u (i : ℕ) : delta i ≤ 1/2 := by
  unfold delta
  exact one_div_le_one_div_of_le (by norm_num)
    (le_self_pow₀ (by norm_num) (by omega))

theorem delta_rat (i : ℕ) : RatReal (delta i) :=
  RatReal.div ⟨1,by simp⟩ (RatReal.pow ⟨2,by norm_num⟩ _)

theorem delta_step (i : ℕ) : 2 * delta (i+1) = delta i := by
  unfold delta
  rw [show i+1+10=i+10+1 by omega, pow_succ]
  ring


structure Stage (ε : ℝ) (i : ℕ) where
  t : Test
  τ : Torus (delta i/4)
  pad : Tile ε
  named : pad.B = padAlphabet τ
  slow : ℝ
  slow_pos : 0 < slow
  speed : slow ≤ pad.γ / 2
  loss : pad.η ≤ delta i / 4
  size : pad.γ * dim t ≤ 2
  D : ℕ
  dim_pos : 0 < D
  cost : ℕ
  N : ℕ
  min : i + 1 ≤ N
  sparse : (pad.ℓ+1+cost)^4 ≤ N
  ops : opBound D * opBound (dim t) ≤ N
  jumps : τ.P ≤ N

variable {ε : ℝ} {i : ℕ}

def Tile.clean (z : Tile ε) := (1-z.η)*z.γ

structure Step (x : Stage ε i) where
  y : Stage ε (i+1)
  m : ℕ
  j : ℕ
  m_pos : 0 < m
  old : y.D = x.D * (dim x.t * m^3)
  z : Tile ε
  named : z.B = testAlphabet y.t (Fin (j+1))
  grow : 2*x.N < y.N
  cost : y.cost = x.cost + z.cost + y.pad.cost
  start : x.pad.ℓ ≤ z.offset
  follow : z.ℓ ≤ y.pad.offset
  far1 : x.N ≤ z.gap
  far2 : x.N ≤ y.pad.gap
  shrink1 : z.γ ≤ x.pad.γ / 2
  shrink2 : y.pad.γ ≤ z.γ / 2
  fast : ℝ
  fast_ge : y.slow ≤ fast
  fast_small : fast * ((i:ℝ)+1) ≤ 1
  collisions : 2*(8/(m:ℝ)^3)*(x.pad.γ / z.γ) ≤ delta i
  pos : 0 < z.clean
  speed : z.γ ≤ y.slow + z.clean
  loss : (z.γ - z.clean) / y.slow ≤ delta (i+1)
  tail : 2*(1/(y.t.L:ℝ))*(z.clean/y.slow) ≤ 2*delta (i+1)
  small : fast * ((y.D:ℝ)*y.t.r) ≤ delta (i+1)
  future : 2*y.pad.γ / fast ≤ 2*delta (i+1)
  budget : ∃ k D : ℕ, 0 < k ∧ 0 < D ∧
    1 ≤ (k:ℝ)*y.t.p*delta (i+1) ∧
    1 + 2*(1/z.clean) ≤ delta (i+1)*D ∧
    (y.t.L:ℝ)^2 ≤ delta (i+1)*((j:ℝ)+1) ∧
    k*D + (y.t.L+1+(i+1+10)) + 1 ≤ dim x.t * m^3

end LiouvilleProblem.Tensor.Schedule
