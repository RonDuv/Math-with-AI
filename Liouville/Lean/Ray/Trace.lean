import Ray.Screen

/-! The excursion hypotheses required for the tensor induction. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Tensor Bank Classical TraceCalc

namespace TraceCalc

variable {C : ℕ → Alphabet} (d : Tensor.Geometry C) (W : Charge)
variable {p : ∀ i, (C i).A → ℝ}

theorem highest_seen (i : ℕ) (l : List (Letter C)) (h : highest i l) :
    seen (fun x => x.1 = i) l := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h.1
  have hx' := List.mem_filter.mp hx
  have hu : i ≤ x.1 := of_decide_eq_true hx'.2
  have hh := (high_empty (i+1) l).mp h.2
  have hn : ¬ i+1 ≤ x.1 := fun he => hh ⟨x,hx'.1,he⟩
  exact ⟨x,hx'.1,by omega⟩

theorem upper (h : Tuned d W p) (i : ℕ) :
    (d.ray.records W).mass (fun u => highest i (out d 1 u)) ≤ d.γ i := by
  rw [prob_to_rates, h.1, div_le_iff₀ d.ε_pos, mul_comm]
  have hs := source_cat d W h i
  let q := fun x : Letter C => x.1 = i
  exact (prob_mono d W (highest_seen i) 1).trans
    ((le_green (u := prob d W (seen q)) (fun z => (prob_bounds _ _ _ z).2)
      (seen_zero d W q) (source_nn d W q) hs (seen_le d W q) 1).trans_eq (green_one hs))


theorem simple (h : Tuned d W p) (i : ℕ) (a : (C i).A) (b : Bool) :
    (1-d.η i)*d.γ i*p i a/2 ≤
      (d.ray.records W).mass (fun u => high i (out d 1 u) = [⟨i,a,b⟩]) := by
  let x : Letter C := ⟨i,a,b⟩
  let q := fun y : Letter C => i ≤ y.1
  have ha := source_single d W h i a b
  have hh := simple_green (prob_bounds d W (unique x)) (prob_bounds d W (seen q))
    (unique_zero d W x) (seen_zero d W q)
    (source_nn d W _) (source_nn d W _) ha (source_tail d W h i)
    (source_support d W x) (unique_lap d W x) (seen_le d W q)
  have hp := ha.nonneg (source_nn _ _ _)
  have ht : tail d i ≤ 2*d.γ i := d.γ_tail i
  have hc : 2*(d.ℓ i:ℝ)*(d.ε*tail d i) ≤ d.η i := by
    calc
      _ ≤ 2*(d.ℓ i:ℝ)*(d.ε*(2*d.γ i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht d.ε_pos.le) (by positivity)
      _ = d.η i := by unfold Tensor.Geometry.η; ring
  change _ ≤ (d.ray.records W).mass (fun u => unique x (out d 1 u))
  rw [prob_to_rates, h.1, le_div_iff₀ d.ε_pos]
  calc
    _ = (1-d.η i) * (d.ε * d.γ i * p i a / 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (sub_le_sub_left hc 1) hp).trans hh

theorem trace (h : Tuned d W p) :
    Trace C d.γ d.η p (out d 1) (d.ray.records W) :=
  ⟨simple d W h, upper d W h⟩

theorem first :
    Trace C d.γ d.η (fun i => (C i).P) (out d 1)
      (d.ray.records (Charge.first d.ε d.ε_pos)) :=
  trace d _ (first_tuned d)

theorem second :
    Trace C d.γ d.η (fun i => (C i).Q) (out d 1)
      (d.ray.records (Charge.second d.ε d.ε_pos)) :=
  trace d _ (second_tuned d)

end TraceCalc
end LiouvilleProblem.Ray

