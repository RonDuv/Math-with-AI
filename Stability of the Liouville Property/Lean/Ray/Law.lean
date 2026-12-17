import Ray.Basic

/-! Positive rates on the six matching colors and a write. -/

set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Bank

structure Charge where
  ε : ℝ
  w : Bool → ℝ
  pos : 0 < ε
  w_pos : ∀ t, 0 < w t

namespace Charge

def first (ε : ℝ) (he : 0 < ε) : Charge := ⟨ε, chargeP, he, fun _ => zero_lt_one⟩
def second (ε : ℝ) (he : 0 < ε) : Charge :=
  ⟨ε, chargeQ, he, by intro b; cases b <;> norm_num [chargeQ]⟩

variable (W : Charge)

def M : ℝ := total W.ε W.w

theorem rate_pos (s : Option Color) : 0 < rate W.ε W.w s := by
  rcases s with _|⟨_|t,b⟩
  · exact W.pos
  · exact zero_lt_one
  · exact W.w_pos t

theorem total_pos : 0 < W.M :=
  Finset.sum_pos (fun a _ => W.rate_pos a) Finset.univ_nonempty

def law : Law (Option Color) where
  val s := rate W.ε W.w s / W.M
  nonneg s := div_nonneg (W.rate_pos s).le W.total_pos.le
  norm := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ W.total_pos.ne'

theorem law_pos (s : Option Color) : 0 < W.law.val s :=
  div_pos (W.rate_pos s) W.total_pos

@[simp] theorem write : W.law.val none = W.ε / W.M := rfl

@[simp] theorem line (b : Bool) :
    W.law.val (some (none,b)) = 1 / W.M := rfl

@[simp] theorem cycle (t b : Bool) :
    W.law.val (some (some t,b)) = W.w t / W.M := rfl

end Charge
end LiouvilleProblem.Ray
