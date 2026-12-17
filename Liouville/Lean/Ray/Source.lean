import Ray.Record
import Ray.Green
import Tensor.Geometry

/-! The nominal rates, grouped by category, computed on the effective half-line. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Tensor Classical Bank

namespace TraceCalc
variable {C : ℕ → Alphabet} (d : Tensor.Geometry C) (W : Charge)

def edge (j : Cycle C) : ℝ := W.w j.2.2 / (d.len j : ℝ)

theorem edge_nn (j : Cycle C) : 0 ≤ edge d W j :=
  div_nonneg (W.w_pos _).le (by positivity)

def Tuned (p : ∀ i, (C i).A → ℝ) : Prop :=
  W.ε = d.ε ∧ (∀ i, ∑ a, p i a = 1) ∧
  ∀ i (a : (C i).A), edge d W ⟨i,a,false⟩ + edge d W ⟨i,a,true⟩ =
    d.ε * d.γ i * p i a / 2

theorem first_tuned :
    Tuned d (Charge.first d.ε d.ε_pos) (fun i => (C i).P) :=
  ⟨rfl, fun i => (C i).normP, d.μ⟩

theorem second_tuned :
    Tuned d (Charge.second d.ε d.ε_pos) (fun i => (C i).Q) :=
  ⟨rfl, fun i => (C i).normQ, d.ν⟩

/-- The count of allowed orientations on one cycle. -/
def both (j : Cycle C) (q : Letter C → Prop) : ℝ :=
  bit (q (oriented j true)) + bit (q (oriented j false))

def source (q : Letter C → Prop) (n : ℕ) : ℝ :=
  match d.ray.locate (n+1 : ℕ) with
  | none => 0
  | some j => edge d W j * both j q

theorem source_nn (q : Letter C → Prop) (n : ℕ) : 0 ≤ source d W q n := by
  unfold source
  split
  · exact le_rfl
  · exact mul_nonneg (edge_nn _ _ _) (add_nonneg (bit_nonneg _) (bit_nonneg _))

def index (j : Cycle C) : ℕ := d.pos j - 1

theorem index_inj : Function.Injective (index d) := by
  intro j k h
  apply d.pos_inj
  unfold index at h
  have := d.pos_min j
  have := d.pos_min k
  omega

theorem source_index (q : Letter C → Prop) (j : Cycle C) :
    source d W q (index d j) = edge d W j * both j q := by
  have hp : index d j + 1 = d.ray.pos j := by
    change d.pos j - 1 + 1 = d.pos j
    have := d.pos_min j
    omega
  rw [source, hp, d.ray.locate_pos]


theorem source_missing (q : Letter C → Prop) (n : ℕ) (hn : n ∉ Set.range (index d)) :
    source d W q n = 0 := by
  have h : d.ray.locate (n+1 : ℕ) = none := by
    apply d.ray.locate_none
    intro j hj
    change (d.pos j : ℤ) = ((n+1:ℕ):ℤ) at hj
    exact hn ⟨j, by unfold index; omega⟩
  rw [source,h]

theorem source_hs (q : Letter C → Prop) {m : ℝ} (a : ℕ → ℝ)
    (h : ∀ i, ∑ t : (C i).A × Bool, edge d W ⟨i,t⟩ * both ⟨i,t⟩ q = a i)
    (ha : HasSum a m) : HasSum (source d W q) m := by
  apply ((index_inj d).hasSum_iff (source_missing d W q)).mp
  apply hs_sigma (fun j => source_nn _ _ _ _) _ ha
  intro i
  rw [← h i]
  apply (hasSum_fintype _).congr_fun
  intro t
  exact source_index d W q ⟨i,t⟩

variable {p : ∀ i, (C i).A → ℝ}

theorem joined (h : Tuned d W p) (q : Letter C → Prop) (i : ℕ) :
    ∑ t : (C i).A × Bool, edge d W ⟨i,t⟩ * both ⟨i,t⟩ q =
    ∑ a : (C i).A, d.ε * d.γ i * p i a / 2 * both ⟨i,a,false⟩ q := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_bool, ← h.2.2 i a, add_mul, add_comm]
  rfl

theorem joined_category (h : Tuned d W p) (q : ℕ → Prop) (i : ℕ) :
    ∑ t : (C i).A × Bool, edge d W ⟨i,t⟩ * both ⟨i,t⟩ (fun a => q a.1) =
      if q i then d.ε * d.γ i else 0 := by
  rw [joined d W h]
  by_cases hh : q i
  · have he (a : (C i).A) :
        d.ε * d.γ i * p i a / 2 * both ⟨i,a,false⟩ (fun b : Letter C => q b.1) =
          d.ε * d.γ i * p i a := by
      simp [both, oriented, bit, hh]
      ring
    simp_rw [he]
    rw [← Finset.mul_sum, h.2.1 i, mul_one, ite_eq_left hh]
  · simp [both, oriented, bit, hh]


def tail (i : ℕ) := ∑' j : ℕ, if i ≤ j then d.γ j else 0

theorem source_tail (h : Tuned d W p) (i : ℕ) :
    HasSum (source d W (fun a => i ≤ a.1)) (d.ε * tail d i) := by
  have hs : Summable (fun j => if i ≤ j then d.γ j else 0) :=
    d.γ_sum.of_nonneg_of_le
      (fun j => by split <;> first | exact (d.γ_pos _).le | exact le_rfl)
      (fun j => by split <;> first | exact le_rfl | exact (d.γ_pos _).le)
  apply source_hs d W _ _ (joined_category d W h (fun n => i ≤ n))
  apply (hs.hasSum.mul_left d.ε).congr_fun
  intro n
  by_cases hn : i ≤ n <;> simp [hn]

theorem source_cat (h : Tuned d W p) (i : ℕ) :
    HasSum (source d W (fun a => a.1 = i)) (d.ε * d.γ i) := by
  apply source_hs d W _ _ (joined_category d W h (fun n => n = i))
  apply (hasSum_ite_eq i (d.ε * d.γ i)).congr_fun
  intro n
  by_cases hn : n=i <;> simp [hn]


theorem source_single (h : Tuned d W p) (i : ℕ) (a : (C i).A) (b : Bool) :
    HasSum (source d W (fun x => x = ⟨i,a,b⟩)) (d.ε * d.γ i * p i a / 2) := by
  apply source_hs d W _ _ _ (hasSum_ite_eq i (d.ε * d.γ i * p i a / 2))
  intro n
  rw [joined d W h]
  by_cases hn : n = i
  · subst n
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · cases b <;> simp [both, oriented, bit]
    · intro x _ hxa
      simp [both, oriented, bit, hxa]
    · simp
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro x _
    simp [both, oriented, bit, hn]

theorem source_support (a : Letter C) (n : ℕ) (hn : d.ℓ a.1 ≤ n) :
    source d W (fun x => x = a) n = 0 := by
  rw [source]
  split
  · rfl
  next j he =>
    have hp := d.ray.pos_of_locate he
    change (d.pos j : ℤ) = ((n+1:ℕ):ℤ) at hp
    have h (b : Bool) : oriented j b ≠ a := by
      intro hx
      have hj := congrArg Sigma.fst hx
      change j.1 = a.1 at hj
      have hl := d.le_ℓ j
      rw [hj] at hl
      omega
    simp [both, bit, h]

end TraceCalc
end LiouvilleProblem.Ray
