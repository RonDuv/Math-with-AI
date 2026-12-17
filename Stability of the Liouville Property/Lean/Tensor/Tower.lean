import Tensor.PadStage

/-! Finite products of pointed spaces and compatible sequences of tables. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical
variable {X V : Type} [AddCommGroup V] [Module F V]

theorem pivot_base (r : Rates X) (g : X → Aut V) (v : V) (hv : v ≠ 0) :
    1/2 ≤ r.pivot g v 1 := by
  have h (u : LowerWord X) : 1 ≤ (size g v u : ℝ) + survives g v u := by
    rw [← size_write]
    have hs : Submodule.span F {v} ≤ space g v (none::u) := by
      rw [space]
      exact le_sup_left
    have hd := Submodule.finrank_mono hs
    rw [finrank_span_singleton hv] at hd
    exact_mod_cast hd
  have hr : (r.write.stopped zero_lt_one).Has (fun w => (size g v w : ℝ))
      (r.rank g v 1) := r.hs_rank g v zero_lt_one
  have hp : (r.write.stopped zero_lt_one).Has (survives g v) (r.pivot g v 1) :=
    r.hs_pivot g v zero_lt_one
  have hle := ((r.write.stopped zero_lt_one).has_const 1).le (hr.add hp) h
  linarith [r.renewal g v zero_lt_one]

structure Pointed where
  V : Type
  [add : AddCommGroup V]
  [modV : Module F V]
  [dim : FiniteDimensional F V]
  v : V
  ne : v ≠ 0

attribute [instance] Pointed.add Pointed.modV Pointed.dim

def unitPoint : Pointed where
  V := F
  v := 1
  ne := one_ne_zero

def Pointed.adjoin (b : Pointed) [FiniteDimensional F V] (x : V) (hx : x ≠ 0) : Pointed where
  V := b.V ⊗[F] V
  v := b.v ⊗ₜ[F] x
  ne := tmul_ne b.ne hx

namespace Plan
variable (p : Plan)

def old : ℕ → Pointed
  | 0 => unitPoint
  | i+1 => (old i).adjoin (p.e i) (p.e_ne i)

abbrev Space (i : ℕ) := (p.old i).V
abbrev Tables := ∀ i, p.Table i

def act (T : p.Tables) : ∀ i, Letter p.C → Aut (p.Space i)
  | 0 => fun _ => 1
  | i+1 => p.complete i (act T i) (T i)

def point (i : ℕ) := (p.old i).v ⊗ₜ[F] (p.t i).v

def initial (T : p.Tables) (i : ℕ) := p.before i (p.act T i)

theorem point_ne (i : ℕ) : p.point i ≠ 0 := tmul_ne (p.old i).ne (p.t i).v_ne

theorem dim_space (i : ℕ) : finrank F (p.Space i) = oldDim p.t p.m i := by
  induction i with
  | zero =>
    change finrank F F = _
    simp [oldDim]
  | succ i ih =>
    change finrank F (p.Space i ⊗[F] p.E i) = _
    rw [Module.finrank_tensorProduct, ih, oldDim_succ]

theorem act_inv (T : p.Tables) (i : ℕ) (a : Letter p.C) :
    p.act T i (reverse a) = (p.act T i a)⁻¹ := by
  induction i with
  | zero => simp [act]
  | succ i ih =>
    change tensor (p.act T i (reverse a)) (p.fullAt i (T i) (reverse a)) =
      (tensor (p.act T i a) (p.fullAt i (T i) a))⁻¹
    rw [ih, fullAt_inv, tensor_inv]

theorem act_agree (S T : p.Tables) (i : ℕ) (h : ∀ j < i, S j = T j) :
    p.act S i = p.act T i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change p.complete i (p.act S i) (S i) = p.complete i (p.act T i) (T i)
    rw [ih (fun j hj => h j (by omega)), h i (by omega)]

theorem initial_agree (S T : p.Tables) (i : ℕ) (h : ∀ j < i, S j = T j) :
    p.initial S i = p.initial T i := by
  unfold initial
  rw [p.act_agree S T i h]

variable {read : X → List (Letter p.C)} {r : Rates X}

def safe (read : X → List (Letter p.C)) (r : Rates X) (i : ℕ) (T : p.Tables) : Prop :=
  1/3 + 12*delta i ≤ restricted r read (2*i) (p.initial T i) (p.point i) (p.slow i)

theorem safe_zero (read : X → List (Letter p.C)) (r : Rates X) (T : p.Tables) :
    p.safe read r 0 T := by
  unfold safe restricted
  rw [p.slow_zero]
  exact le_trans (by norm_num [delta]) (pivot_base _ _ _ (p.point_ne 0))

theorem extend_safe (tr : p.TrQ read r) (i : ℕ) (T : p.Tables) (ht : p.safe read r i T) :
    ∃ S : p.Tables, p.safe read r (i+1) S ∧ ∀ j < i, S j = T j := by
  have hpad := p.pad_lower i (p.act T i) (p.old i).v tr (p.old i).ne ht
  obtain ⟨t,hnext⟩ := p.test_lower i (p.act T i) (p.old i).v tr (p.old i).ne hpad
  let S : p.Tables := Function.update T i t
  have he (j : ℕ) (hj : j < i) : S j = T j := Function.update_of_ne hj.ne _ _
  refine ⟨S, ?_, he⟩
  change 1/3 + 12*delta (i+1) ≤ restricted r read (2*(i+1))
    (p.nextTest i (p.act S i) (S i)) (p.newVec i (p.old i).v) (p.slow (i+1))
  rw [p.act_agree S T i he, show S i = t from Function.update_self _ _ _]
  exact le_trans (by linarith only [delta_half i, delta_pos (i+1)]) hnext

theorem upper_all (tr : p.TrP read r) (i : ℕ) (T : p.Tables) :
    restricted r read (2*(i+1)) (p.initial T (i+1)) (p.point (i+1)) (p.fast i) ≤
      4 * delta (i+1) :=
  p.test_upper i (p.act T i) (p.old i).v tr (T i) (p.old i).ne (p.dim_space i)

end Plan
end LiouvilleProblem.Tensor
