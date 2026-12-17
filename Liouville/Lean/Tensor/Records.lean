import Tensor.Geometry
import Tensor.Compare
import Tensor.Sample

/-! Truncate an abstract record law by the maximum category. -/
open scoped BigOperators
open LiouvilleProblem.RankTest
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

variable {X Y Z V : Type} {C : ℕ → Alphabet} [AddCommGroup V] [Module F V]

def depth : List (Letter C) → ℕ
  | [] => 0
  | a::u => max (a.1+1) (depth u)

theorem high_nil (c : ℕ) (u : List (Letter C)) : high c u = [] ↔ depth u ≤ c := by
  induction u with
  | nil => simp [high,depth]
  | cons a u ih =>
    unfold high at *
    by_cases ha : c ≤ a.1
    · simp [ha,depth]
    · simp [ha,depth,ih]
      omega

theorem depth_highest (c : ℕ) (u : List (Letter C)) : highest c u ↔ depth u = c+1 := by
  simp only [highest, ne_eq, high_nil]
  omega

theorem depth_mem {a : Letter C} {u : List (Letter C)} (ha : a ∈ u) : a.1 < depth u := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    rw [depth]
    rcases List.mem_cons.mp ha with rfl | hu
    · omega
    · exact lt_of_lt_of_le (ih hu) (le_max_right _ _)

theorem high_single {c : ℕ} {u : List (Letter C)} {a : Letter C}
    (ha : a.1 = c) (hu : high c u = [a]) : highest c u := by
  refine ⟨by rw [hu]; simp, ?_⟩
  unfold high at *
  by_contra h
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hb,hc⟩ := List.mem_filter.mp hb
  have hc' : c+1 ≤ b.1 := of_decide_eq_true hc
  have hba : b ∈ u.filter (fun x => decide (c ≤ x.1)) :=
    List.mem_filter.mpr ⟨hb,decide_eq_true (by omega)⟩
  rw [hu, List.mem_singleton] at hba
  subst b
  omega

abbrev Below (read : X → List (Letter C)) (c : ℕ) := {x // high c (read x) = []}
abbrev Level (read : X → List (Letter C)) (c : ℕ) := {x // highest c (read x)}

namespace Rates

variable (r : Rates X) (read : X → List (Letter C))

theorem hs_mass (p : X → Prop) :
    HasSum (fun x => if p x then r.wt x else 0) (r.mass p) := by
  exact (r.hs.summable.of_nonneg_of_le
    (g := fun x => if p x then r.wt x else 0)
    (fun x => by split; exact r.nn _; exact le_rfl)
    (fun x => by split; exact le_rfl; exact r.nn _)).hasSum

def restrict (p : X → Prop) : Rates {x // p x} where
  wt := fun x => r.wt x.val
  total := r.mass p
  nn := fun x => r.nn x.val
  hs := by
    apply (hasSum_subtype_iff_indicator (s := {x | p x}) (f := r.wt)).mpr
    apply (r.hs_mass p).congr_fun
    intro x
    by_cases hx : p x <;> simp [Set.indicator, hx]

def below (c : ℕ) : Rates (Below read c) :=
  r.restrict (fun x => high c (read x) = [])

def level (c : ℕ) : Rates (Level read c) :=
  r.restrict (fun x => highest c (read x))

theorem below_total (c : ℕ) :
    (r.below read c).total + (r.level read c).total = (r.below read (c+1)).total := by
  have h := (r.hs_mass (fun x => high c (read x) = [])).add
    (r.hs_mass (fun x => highest c (read x)))
  apply HasSum.unique h
  apply (r.hs_mass (fun x => high (c+1) (read x) = [])).congr_fun
  intro x
  simp only [high_nil,depth_highest]
  split_ifs <;> first | omega | simp_all

theorem below_limit {γ η : ℕ → ℝ} {p : ∀ i, (C i).A → ℝ}
    (tr : Trace C γ η p read r) (hc : ∀ c, 0 ≤ γ c)
    (hg : Summable γ) (c : ℕ) (ht : (∑' j : ℕ, if c ≤ j then γ j else 0) ≤ 2 * γ c) :
    r.total ≤ (r.below read c).total + 2 * γ c := by
  let g := fun j : ℕ => if c ≤ j then γ j else 0
  have hn : ∀ j, 0 ≤ g j := by intro j; unfold g; split; exact hc _; exact le_rfl
  have hs : Summable g := hg.of_nonneg_of_le hn (by intro j; unfold g; split; exact le_rfl; exact hc _)
  have h (n : ℕ) : (r.below read n).total ≤ (r.below read c).total +
      ∑ j ∈ Finset.range n, g j := by
    induction n with
    | zero =>
      rw [Finset.range_zero,Finset.sum_empty,add_zero]
      apply hasSum_le (hf := r.hs_mass (fun x => high 0 (read x) = []))
        (hg := r.hs_mass (fun x => high c (read x) = []))
      intro x
      by_cases hx : depth (read x) ≤ 0
      · simp [high_nil,hx,hx.trans (Nat.zero_le c)]
      · simp only [high_nil, ite_eq_right hx]
        split
        · exact r.nn _
        · exact le_rfl
    | succ n ih =>
      by_cases hn' : c ≤ n
      · rw [← r.below_total, Finset.sum_range_succ, ← add_assoc]
        exact add_le_add ih (by simpa [g,hn',level,restrict] using tr.upper n)
      · have hh : n+1 ≤ c := by omega
        refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hn j))
        apply hasSum_le (hf := r.hs_mass (fun x => high (n+1) (read x) = []))
          (hg := r.hs_mass (fun x => high c (read x) = []))
        intro x
        by_cases hx : depth (read x) ≤ n+1
        · simp [high_nil,hx,hx.trans hh]
        · simp only [high_nil, ite_eq_right hx]
          split
          · exact r.nn _
          · exact le_rfl
  apply hasSum_le_of_sum_le r.hs
  intro s
  let n := s.sup (fun x => depth (read x))
  have hs' : (∑ x ∈ s, r.wt x) ≤ (r.below read n).total := by
    have hsub (x : X) (hx : x ∈ s) : high n (read x) = [] :=
      (high_nil n _).mpr (Finset.le_sup (f := fun y => depth (read y)) hx)
    refine le_trans ?_ (sum_le_hasSum s ?_ (r.hs_mass (fun x => high n (read x) = [])))
    · exact Finset.sum_le_sum fun x hx => by simp [hsub x hx]
    · intro x _
      split
      · exact r.nn _
      · exact le_rfl
  exact hs'.trans ((h n).trans (add_le_add_right
    ((sum_le_hasSum _ (fun i _ => hn i) hs.hasSum).trans ht) _))

end Rates
end LiouvilleProblem.Tensor
