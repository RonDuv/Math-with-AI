import Tensor.Series
import Mathlib.Data.List.OfFn

/-! A finite word drawn by independent choices with a fixed stop rate. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {X Y : Type}

theorem hs_option {f : Option X → ℝ} {a : ℝ} (h : HasSum (fun x => f (some x)) a) :
    HasSum f (a + f none) := by
  let e : Option X ≃ X ⊕ Unit := Equiv.optionEquivSumPUnit X
  apply e.symm.hasSum_iff.mp
  apply HasSum.sum
  · exact h
  · exact hasSum_unique _

def consEquiv (X : Type) : Option (X × List X) ≃ List X where
  toFun := fun a => match a with
    | none => []
    | some (x, u) => x :: u
  invFun := fun u => match u with
    | [] => none
    | x :: w => some (x, w)
  left_inv := by rintro (_ | ⟨x,u⟩) <;> rfl
  right_inv := by rintro (_ | ⟨x,u⟩) <;> rfl

theorem hs_cons {f : List X → ℝ} {a : ℝ}
    (h : HasSum (fun z : X × List X => f (z.1 :: z.2)) a) :
    HasSum f (a + f []) := by
  apply (consEquiv X).hasSum_iff.mp
  exact hs_option h

structure Rates (X : Type) where
  wt : X → ℝ
  total : ℝ
  nn : ∀ x, 0 ≤ wt x
  hs : HasSum wt total

namespace Rates

variable (r : Rates X)

theorem total_nonneg : 0 ≤ r.total := r.hs.nonneg r.nn

def union (b : Rates Y) : Rates (X ⊕ Y) where
  wt := Sum.elim r.wt b.wt
  total := r.total + b.total
  nn := by rintro (x | y); exact r.nn x; exact b.nn y
  hs := HasSum.sum r.hs b.hs

def write : Rates (Option X) where
  wt := fun a => match a with
    | none => 1
    | some x => r.wt x
  total := r.total + 1
  nn := by rintro (_ | x); exact zero_le_one; exact r.nn x
  hs := hs_option r.hs

def stop (s : ℝ) (u : List X) : ℝ :=
  s/(s+r.total) * (u.map fun x => r.wt x/(s+r.total)).prod

theorem stop_nil (s : ℝ) : r.stop s [] = s/(s+r.total) := by
  simp [stop]

theorem stop_cons (s : ℝ) (x : X) (u : List X) :
    r.stop s (x :: u) = r.wt x / (s+r.total) * r.stop s u := by
  simp only [stop, List.map_cons, List.prod_cons]
  ring

theorem stop_cons' (s : ℝ) (x : X) (u : List X) :
    r.stop s (x :: u) = (r.wt x * r.stop s u) / (s+r.total) := by
  rw [stop_cons]
  ring

theorem stop_ofFn {n : ℕ} (s : ℝ) (x : Fin n → X) :
    r.stop s (List.ofFn x) = s/(s+r.total) * ∏ i, r.wt (x i)/(s+r.total) := by
  simp [stop, List.map_ofFn, List.prod_ofFn]

variable {s : ℝ}

theorem total_pos (hs : 0 < s) : 0 < s + r.total :=
  add_pos_of_pos_of_nonneg hs r.total_nonneg

theorem stop_nn (hs : 0 < s) (u : List X) : 0 ≤ r.stop s u := by
  induction u with
  | nil => exact (r.stop_nil s).symm ▸ (div_nonneg hs.le (r.total_pos hs).le)
  | cons x u ih =>
    rw [stop_cons]
    exact mul_nonneg (div_nonneg (r.nn _) (r.total_pos hs).le) ih

theorem hs_length (hs : 0 < s) {f : ℕ → ℝ} {a : ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : HasSum (fun n => geom s r.total n * f n) a) :
    HasSum (fun u => r.stop s u * f u.length) a := by
  apply List.equivSigmaTuple.symm.hasSum_iff.mp
  refine hs_sigma (fun z => mul_nonneg (r.stop_nn hs _) (hf _)) ?_ h
  intro n
  have ht := hs_power_tuple n _ _ (fun x => div_nonneg (r.nn x) (r.total_pos hs).le)
    (r.hs.div_const (s+r.total))
  apply ((ht.mul_left (s/(s+r.total))).mul_right (f n)).congr_fun
  intro x
  simp only [Function.comp_apply, List.equivSigmaTuple_symm_apply, stop_ofFn, List.length_ofFn]

theorem hs_stop (hs : 0 < s) : HasSum (r.stop s) 1 := by
  simpa using r.hs_length hs (a := 1) (f := fun _ => 1) (fun _ => zero_le_one)
    (by simpa using geom_total hs r.total_nonneg)

theorem hs_first (hs : 0 < s) :
    HasSum (fun u => r.stop s u * u.length) (r.total/s) :=
  r.hs_length hs (f := fun n => n) (fun n => by positivity) (geom_first hs r.total_nonneg)

theorem hs_second (hs : 0 < s) :
    HasSum (fun u => r.stop s u * (u.length : ℝ)^2) (r.total/s*(1+2*(r.total/s))) :=
  r.hs_length hs (f := fun n => (n : ℝ)^2) (fun n => by positivity) (geom_sq hs r.total_nonneg)

end Rates
end LiouvilleProblem.Tensor
