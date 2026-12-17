import Boundary.RankEntropy

/-! A forced write between two words can only help by the pivot of the suffix.
    This comparison is at fixed physical time and makes no excursion assumption. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Frequency
open Bank Tensor RankTest Boundary

variable {A V : Type} [AddCommGroup V] [Module F V]
variable (g : A → Tensor.Aut V) (v : V)

theorem space_insert (x y : List (Option A)) :
    space g v (x ++ y) ≤ space g v (x ++ none :: y) := by
  rw [space_append, space_append, space]
  exact sup_le_sup_left (Submodule.map_mono le_sup_right) _

theorem survives_insert (x y : List (Option A)) :
    survives g v (x ++ none :: y) ≤ survives g v (x ++ y) := by
  by_cases h : v ∈ space g v (x ++ y)
  · simp [survives, flag, h, space_insert g v x y h]
  · simpa [survives, flag, h] using survives_le_one g v (x ++ none :: y)

theorem cost_insert (x y : List (Option A)) :
    (Tensor.size g v (x ++ none :: y) : ℝ) ≤ Tensor.size g v (x ++ y) + survives g v y := by
  induction x with
  | nil => exact (size_write g v y).le
  | cons a x ih =>
    cases a with
    | some a => simpa only [List.cons_append, size_move] using ih
    | none =>
      simp only [List.cons_append, size_write]
      linarith only [ih,survives_insert g v x y]

variable [Fintype A] (P Q : Law (Option A))

def R (k : ℕ) : ℝ := P.E k (fun l => (Tensor.size g v l : ℝ))
def S (k : ℕ) : ℝ := P.E k (survives g v)
def H (n k : ℕ) : ℝ :=
  Q.E n fun x => P.E k fun y => (Tensor.size g v (x ++ y) : ℝ)
def J (n k : ℕ) : ℝ :=
  Q.E n fun x => P.E k fun y => (Tensor.size g v (x ++ none :: y) : ℝ)

@[simp] theorem R_zero : R g v P 0 = 0 := by
  have h : Tensor.size g v [] = 0 := Nat.eq_zero_of_le_zero (size_le g v [])
  simp [R, Law.zero, h]

@[simp] theorem H_left (k : ℕ) : H g v P Q 0 k = R g v P k := by
  simp [H, Law.zero, R]

@[simp] theorem H_right (n : ℕ) : H g v P Q n 0 = R g v Q n := by
  simp [H, Law.zero, R]

theorem R_succ (k : ℕ) :
    R g v P (k+1) = R g v P k + P.val none * S g v P k :=
  rank_increment g v P k

theorem S_anti (k n : ℕ) : S g v P (k+n) ≤ S g v P k := by
  rw [S, S, P.split]
  exact P.mono _ fun x _ => P.le _ fun y _ => survives_append_le g v x y

theorem R_step (k : ℕ) : R g v P k ≤ R g v P (k+1) := by
  rw [R_succ]
  exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _)
    ((P.const k 0).symm.le.trans (P.mono _ fun l _ => survives_nonneg g v l)))

theorem J_lower (n k : ℕ) : H g v P Q n k ≤ J g v P Q n k := by
  unfold H J
  exact Q.mono _ fun x _ => P.mono _ fun y _ =>
    Nat.cast_le.mpr (Submodule.finrank_mono (space_insert g v x y))

theorem J_upper (n k : ℕ) : J g v P Q n k ≤ H g v P Q n k + S g v P k := by
  unfold J H S
  rw [← Q.const n (P.E k _), ← Q.add]
  apply Q.mono
  intro x _
  rw [← P.add]
  exact P.mono _ fun y _ => cost_insert g v x y

/-- Q is P with some independent steps replaced by a forced write. -/
structure Mix (P Q : Law (Option A)) (q : ℝ) : Prop where
  pos : 0 < q
  le : q ≤ 1
  eval : ∀ f : Option A → ℝ, (∑ a, Q.val a * f a) =
    q * (∑ a, P.val a * f a) + (1-q) * f none

theorem H_succ {q : ℝ} (h : Mix P Q q) (n k : ℕ) :
    H g v P Q (n+1) k = q * H g v P Q n (k+1) + (1-q) * J g v P Q n k := by
  unfold H J
  rw [Q.split n 1, ← Q.mul, ← Q.mul, ← Q.add]
  apply Q.congr
  intro x _
  rw [show 1 = 0+1 by rfl, Q.cons, P.cons k]
  simp only [Law.zero, List.append_assoc, List.cons_append, List.nil_append]
  exact h.eval _

end LiouvilleProblem.Frequency
