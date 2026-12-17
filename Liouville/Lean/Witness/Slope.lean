import Witness.Interpolation

/-! The write rate can be changed in either direction. We only need the
    sign of the limiting rank per step and work with linear lower bounds. -/
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Frequency
open Bank Tensor RankTest Boundary

variable {A V : Type} [Fintype A] [AddCommGroup V] [Module F V]
variable (g : A → Tensor.Aut V) (v : V) (P : Law (Option A))

def Positive : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ P.E n (survives g v)
def Slope : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * n ≤ R g v P n

theorem vanish_iff :
    (∀ ε : ℝ, 0 < ε → ∃ n, P.E n (survives g v) < ε) ↔ ¬ Positive g v P := by
  unfold Positive
  push Not
  rfl

theorem tangent (k n : ℕ) :
    R g v P (k+n) ≤ R g v P k + (P.val none * S g v P k) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, R_succ, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (S_anti _ _ _ k n) (P.nonneg _))

theorem slope_iff (hw : 0 < P.val none) :
    Slope g v P ↔ Positive g v P := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c/P.val none, div_pos hc hw, ?_⟩
    intro k
    rw [div_le_iff₀ hw, mul_comm]
    change c ≤ P.val none * S g v P k
    by_contra! hn
    obtain ⟨n,hn'⟩ := exists_nat_gt (R g v P k / (c - P.val none * S g v P k))
    rw [div_lt_iff₀ (sub_pos.mpr hn)] at hn'
    have he := (h (k+n)).trans (tangent g v P k n)
    rw [Nat.cast_add] at he
    linarith only [he,hn',mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) k)]
  · rintro ⟨c,hc,h⟩
    exact ⟨_,mul_pos hw hc,linear_rank g v P h⟩

variable {P Q : Law (Option A)} {q : ℝ}

theorem positive_iff (h : Mix P Q q) (hw : 0 < P.val none) (hw' : 0 < Q.val none) :
    Positive g v P ↔ Positive g v Q := by
  rw [← slope_iff g v P hw, ← slope_iff g v Q hw']
  constructor
  · rintro ⟨c,hc,hc'⟩
    refine ⟨q*c, mul_pos h.pos hc, ?_⟩
    intro n
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hc' n) h.pos.le).trans (comparison g v h hw n).1
  · rintro ⟨c,hc,hc'⟩
    let K := 1 + (1-q)/(q*P.val none)
    have hk : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (sub_nonneg.mpr h.le) (mul_pos h.pos hw).le)
    refine ⟨c/K, div_pos hc hk, ?_⟩
    intro n
    rw [div_mul_eq_mul_div, div_le_iff₀ hk, mul_comm (R _ _ _ n)]
    exact (hc' n).trans (comparison g v h hw n).2

end LiouvilleProblem.Frequency
