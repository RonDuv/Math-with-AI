import Schedule.Basics
import Schedule.Placement

/-! A dependent sequence of choices gives one complete graph before
any of the table entries are known. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Schedule

structure Chain (ε : ℝ) where
  stage : ∀ i, Stage ε i
  step : ∀ i, Step (stage i)
  eq : ∀ i, stage (i+1) = (step i).y
  zero : (stage 0).slow = 1
  first : (stage 0).D = 1
  cost : (stage 0).cost = (stage 0).pad.cost

variable {ε : ℝ}

theorem chain (x : Stage ε 0) (hs : x.slow = 1) (hd : x.D = 1)
    (hc : x.cost = x.pad.cost) (next : ∀ {i} (z : Stage ε i), Nonempty (Step z)) :
    Nonempty (Chain ε) := by
  let y : ∀ i, Stage ε i := Nat.rec (motive := Stage ε) x
    (fun _ z => (Classical.choice (next z)).y)
  exact ⟨⟨y, fun i => Classical.choice (next (y i)), fun i => rfl, hs, hd, hc⟩⟩

namespace Chain
variable (a : Chain ε)

def f (c : ℕ) : Tile ε :=
  if c%2 = 0 then (a.stage (c/2)).pad else (a.step (c/2)).z

@[simp] theorem even (i : ℕ) : a.f (2*i) = (a.stage i).pad := by
  rw [f, ite_eq_left (by omega), show 2*i/2=i by omega]

@[simp] theorem odd (i : ℕ) : a.f (2*i+1) = (a.step i).z := by
  rw [f, ite_eq_right (by omega), show (2*i+1)/2=i by omega]

def N (i : ℕ) := (a.stage i).N

theorem N_growth (i : ℕ) : 2*a.N i < a.N (i+1) := by
  rw [N,N,a.eq]
  exact (a.step i).grow

theorem N_mono : Monotone a.N := by
  apply monotone_nat_of_le_succ
  intro i
  have := a.N_growth i
  omega


theorem sum_cost (i : ℕ) :
    ∑ c ∈ Finset.range (2*i+1), (a.f c).cost = (a.stage i).cost := by
  induction i with
  | zero =>
    rw [a.cost, Nat.mul_zero, Finset.sum_range_one]
    exact congrArg Tile.cost (a.even 0)
  | succ i ih =>
    rw [show 2*(i+1)+1=(2*i+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show 2*i+1+1=2*(i+1) by omega, even, odd, a.eq]
    exact (a.step i).cost.symm

theorem spaced : Spaced a.f a.N := by
  have cases' (c : ℕ) : ∃ i, c = 2*i ∨ c = 2*i+1 := ⟨c/2,by omega⟩
  refine ⟨?_,?_,?_,fun i => (a.stage i).min,a.N_growth,?_⟩
  · intro c
    obtain ⟨i,rfl|rfl⟩ := cases' c
    · rw [even,odd]
      exact (a.step i).shrink1
    · rw [show 2*i+1+1 = 2*(i+1) by omega, even, odd, a.eq]
      exact (a.step i).shrink2
  · intro c
    obtain ⟨i,rfl|rfl⟩ := cases' c
    · rw [even,odd]
      exact (a.step i).start
    · rw [show 2*i+1+1 = 2*(i+1) by omega, even, odd, a.eq]
      exact (a.step i).follow
  · intro i c hi
    obtain ⟨j,rfl|rfl⟩ := cases' c
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [even, a.eq]
      exact (a.N_mono (by omega : i ≤ j)).trans (a.step j).far2
    · rw [odd]
      exact (a.N_mono (by omega : i ≤ j)).trans (a.step j).far1
  · intro i
    rw [a.sum_cost, even]
    exact (a.stage i).sparse

def t (i : ℕ) := (a.stage i).t
def m (i : ℕ) := (a.step i).m

theorem dim_eq (i : ℕ) : oldDim a.t a.m i = (a.stage i).D := by
  induction i with
  | zero => rw [oldDim, Finset.range_zero, Finset.prod_empty, a.first]
  | succ i ih =>
    rw [oldDim, Finset.prod_range_succ, ← oldDim, ih, a.eq]
    exact (a.step i).old.symm


variable (he : 0 < ε)
def geometry := place he a.f a.N a.spaced

theorem γ_even (i : ℕ) : (a.geometry he).γ (2*i) = (a.stage i).pad.γ :=
  congrArg Tile.γ (a.even i)

theorem γ_odd (i : ℕ) : (a.geometry he).γ (2*i+1) = (a.step i).z.γ :=
  congrArg Tile.γ (a.odd i)

theorem η_even (i : ℕ) : (a.geometry he).η (2*i) = (a.stage i).pad.η :=
  congrArg Tile.η (a.even i)

theorem rate (i : ℕ) : testRate (a.geometry he) i = (a.step i).z.clean :=
  congrArg Tile.clean (a.odd i)

def plan : Plan where
  t := a.t
  m := a.m
  m_pos i := (a.step i).m_pos
  j i := (a.step i).j
  τ i := (a.stage i).τ
  C c := (a.f c).B
  C_pad i := by rw [even]; exact (a.stage i).named
  C_test i := by rw [odd,t,a.eq]; exact (a.step i).named
  d := a.geometry he
  slow i := (a.stage i).slow
  fast i := (a.step i).fast
  slow_pos i := (a.stage i).slow_pos
  slow_zero := a.zero
  fast_ge i := by rw [a.eq]; exact (a.step i).fast_ge
  fast_small i := (a.step i).fast_small
  sparse_ops i := by rw [a.dim_eq]; exact (a.stage i).ops
  sparse_walk i := (a.stage i).jumps
  pad_loss i := by rw [a.η_even]; exact (a.stage i).loss
  pad_speed i := by rw [a.γ_even]; exact (a.stage i).speed
  pad_collisions i := by rw [a.γ_even,a.γ_odd]; exact (a.step i).collisions
  test_pos i := by rw [a.rate]; exact (a.step i).pos
  test_speed i := by rw [a.γ_odd,a.eq,a.rate]; exact (a.step i).speed
  test_loss i := by rw [a.γ_odd,a.eq,a.rate]; exact (a.step i).loss
  test_tail i := by rw [t,a.eq,a.rate]; exact (a.step i).tail
  test_small i := by rw [a.dim_eq,t,a.eq]; exact (a.step i).small
  future i := by rw [a.γ_even,a.eq]; exact (a.step i).future
  budget i := by rw [a.rate,t,a.eq]; exact (a.step i).budget

end Chain
end LiouvilleProblem.Tensor.Schedule
