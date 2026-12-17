import Tensor.Stop
import Mathlib.Analysis.Normed.Group.Tannery

/-! Decreasing observations of a state updated by a countable alphabet. -/

open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Tensor Filter

structure Flow (S A : Type) where
  r : Rates A
  pos : 0 < r.total
  step : S → A → S
  pay : S → ℝ
  nn : ∀ y, 0 ≤ pay y
  bound : ∀ y, pay y ≤ 1
  dec : ∀ y a, pay (step y a) ≤ pay y

variable {S A : Type}
namespace Flow
variable (K : Flow S A)

def Ok (f : S → ℝ) : Prop := ∀ y, 0 ≤ f y ∧ f y ≤ K.pay y
def Harmonic (f : S → ℝ) : Prop :=
  ∀ y, HasSum (fun a => K.r.wt a * f (K.step y a)) (K.r.total * f y)

def act (f : S → ℝ) (y : S) : ℝ :=
  (∑' a, K.r.wt a * f (K.step y a)) / K.r.total

theorem has_act {f : S → ℝ} (h : K.Ok f) (y : S) :
    HasSum (fun a => K.r.wt a * f (K.step y a)) (K.r.total * K.act f y) := by
  have hs : Summable (fun a => K.r.wt a * f (K.step y a)) :=
    K.r.hs.summable.of_nonneg_of_le
      (fun a => mul_nonneg (K.r.nn a) (h _).1)
      (fun a => mul_le_of_le_one_right (K.r.nn a) ((h _).2.trans (K.bound _)))
  rw [act, mul_div_cancel₀ _ K.pos.ne']
  exact hs.hasSum


theorem act_ok {f : S → ℝ} (h : K.Ok f) : K.Ok (K.act f) := by
  intro y
  have ha := K.has_act h y
  constructor
  · exact nonneg_of_mul_nonneg_right
      (ha.nonneg fun a => mul_nonneg (K.r.nn a) (h _).1) K.pos
  · apply le_of_mul_le_mul_left _ K.pos
    exact hasSum_le (fun a => mul_le_mul_of_nonneg_left ((h _).2.trans (K.dec y a))
      (K.r.nn a)) ha (K.r.hs.mul_right _)

theorem act_mono {f g : S → ℝ} (hf : K.Ok f) (hg : K.Ok g) (h : ∀ y, f y ≤ g y)
    (y : S) : K.act f y ≤ K.act g y := by
  apply le_of_mul_le_mul_left _ K.pos
  exact hasSum_le (fun a => mul_le_mul_of_nonneg_left (h _) (K.r.nn a))
    (K.has_act hf y) (K.has_act hg y)

def value : ℕ → S → ℝ
  | 0 => K.pay
  | n+1 => K.act (value n)

theorem ok (n : ℕ) : K.Ok (K.value n) := by
  induction n with
  | zero => exact fun y => ⟨K.nn y, le_rfl⟩
  | succ n ih => exact K.act_ok ih

theorem anti (y : S) : Antitone (fun n => K.value n y) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing y with
  | zero => exact (K.ok 1 y).2
  | succ n ih => exact K.act_mono (K.ok (n+1)) (K.ok n) ih y

def limit (y : S) : ℝ := ⨅ n, K.value n y

theorem bounded (y : S) : BddBelow (Set.range fun n => K.value n y) :=
  ⟨0, by rintro _ ⟨n,rfl⟩; exact (K.ok n y).1⟩

theorem limit_le (n : ℕ) (y : S) : K.limit y ≤ K.value n y := ciInf_le (K.bounded y) n

theorem limit_ok : K.Ok K.limit :=
  fun y => ⟨le_ciInf fun n => (K.ok n y).1, K.limit_le 0 y⟩

theorem tends (y : S) : Tendsto (fun n => K.value n y) atTop (𝓝 (K.limit y)) :=
  tendsto_atTop_ciInf (K.anti y) (K.bounded y)

theorem harmonic : K.Harmonic K.limit := by
  intro y
  have ht : Tendsto (fun n => ∑' a, K.r.wt a * K.value n (K.step y a)) atTop
      (𝓝 (∑' a, K.r.wt a * K.limit (K.step y a))) := by
    apply tendsto_tsum_of_dominated_convergence
      (f := fun n a => K.r.wt a * K.value n (K.step y a)) K.r.hs.summable
    · intro a
      exact (K.tends _).const_mul _
    · apply Eventually.of_forall
      intro n a
      rw [Real.norm_of_nonneg (mul_nonneg (K.r.nn a) (K.ok n _).1)]
      exact mul_le_of_le_one_right (K.r.nn a) ((K.ok n _).2.trans (K.bound _))
  have hv := ((tendsto_add_atTop_iff_nat 1).mpr (K.tends y)).const_mul K.r.total
  have hh (n : ℕ) : (∑' a, K.r.wt a * K.value n (K.step y a)) =
      K.r.total * K.value (n+1) y := (K.has_act (K.ok n) y).tsum_eq
  simp_rw [hh] at ht
  exact (K.has_act K.limit_ok y).summable.hasSum_iff.mpr (tendsto_nhds_unique ht hv)

theorem greatest {f : S → ℝ} (hf : K.Ok f) (h : K.Harmonic f) (y : S) :
    f y ≤ K.limit y := by
  apply le_ciInf
  intro n
  induction n generalizing y with
  | zero => exact (hf y).2
  | succ n ih =>
    apply le_of_mul_le_mul_left _ K.pos
    exact hasSum_le (fun a => mul_le_mul_of_nonneg_left (ih _) (K.r.nn a))
      (h y) (K.has_act (K.ok n) y)

end Flow
end LiouvilleProblem.Ray
