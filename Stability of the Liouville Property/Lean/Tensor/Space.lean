import Tensor.Contractions
import Tensor.Words

/-! Prefix columns at designated writes in an arbitrary vector space. -/
open scoped BigOperators
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor
open Classical

variable {X V : Type} [AddCommGroup V] [Module F V]

/-- A letter is either a write (none) or an invertible linear motion. -/
def space (g : X → Aut V) (v : V) : List (Option X) → Submodule F V
  | [] => ⊥
  | none :: u => Submodule.span F {v} ⊔ space g v u
  | some a :: u => (space g v u).map (g a).toLinearMap

def motion (g : X → Aut V) : List (Option X) → Aut V
  | [] => 1
  | none :: u => motion g u
  | some a :: u => g a * motion g u

def writes : List (Option X) → ℕ
  | [] => 0
  | none :: u => writes u + 1
  | some _ :: u => writes u

theorem writes_le (u : List (Option X)) : writes u ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons x u ih => cases x <;> simp only [writes, List.length_cons] <;> omega

theorem writes_append (u w : List (Option X)) : writes (u ++ w) = writes u + writes w := by
  induction u with
  | nil => simp [writes]
  | cons x u ih => cases x <;> simp [writes, ih]; omega

variable (g : X → Aut V) (v : V)

instance finite_space (u : List (Option X)) : FiniteDimensional F (space g v u) := by
  induction u with
  | nil => rw [space]; infer_instance
  | cons x u ih =>
    cases x <;> rw [space] <;> infer_instance

/-- The dimension of the span of all write vectors. -/
def size (u : List (Option X)) : ℕ := finrank F (space g v u)

/-- Whether an extra write at the initial point adds a dimension. -/
def survives (u : List (Option X)) : ℝ := flag (v ∉ space g v u)

theorem survives_nonneg (u : List (Option X)) : 0 ≤ survives g v u := by
  unfold survives flag
  split <;> norm_num

theorem survives_le_one (u : List (Option X)) : survives g v u ≤ 1 := by
  unfold survives flag
  split <;> norm_num

theorem size_write (u : List (Option X)) :
    (size g v (none :: u) : ℝ) = size g v u + survives g v u := by
  unfold size survives flag
  rw [space]
  by_cases h : v ∈ space g v u
  · rw [sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]
    simp [h]
  · have hv : v ≠ 0 := fun he => h ((congrArg (fun z => z ∈ space g v u) he).mpr (space g v u).zero_mem)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (space g v u) (Submodule.span F {v})
    rw [(Submodule.disjoint_span_singleton_of_notMem h).eq_bot,
      finrank_bot, add_zero, finrank_span_singleton hv] at hd
    rw [sup_comm, hd]
    simp [h]

theorem size_move (a : X) (u : List (Option X)) :
    size g v (some a :: u) = size g v u := by
  unfold size
  rw [space, LinearEquiv.finrank_map_eq]

theorem size_le (u : List (Option X)) : size g v u ≤ writes u := by
  induction u with
  | nil => unfold size; rw [space, writes]; exact (finrank_bot F V).le
  | cons x u ih =>
    cases x with
    | some a => rw [size_move, writes]; exact ih
    | none =>
      rw [writes]
      have h : (size g v (none :: u) : ℝ) ≤ ((writes u + 1 : ℕ) : ℝ) := by
        rw [size_write]
        push_cast
        exact add_le_add (by exact_mod_cast ih) (survives_le_one g v u)
      exact_mod_cast h

theorem motion_append (u w : List (Option X)) :
    motion g (u ++ w) = motion g u * motion g w := by
  induction u with
  | nil => simp [motion]
  | cons x u ih => cases x <;> simp [motion, ih, mul_assoc]

theorem map_mul (h k : Aut V) (U : Submodule F V) :
    U.map (h * k).toLinearMap = (U.map k.toLinearMap).map h.toLinearMap := by
  exact Submodule.map_comp _ _ _

theorem space_append (u w : List (Option X)) :
    space g v (u ++ w) = space g v u ⊔ (space g v w).map (motion g u).toLinearMap := by
  induction u with
  | nil =>
    simp only [List.nil_append, space, motion, bot_sup_eq]
    exact (Submodule.map_id _).symm
  | cons x u ih =>
    cases x with
    | none => simp only [List.cons_append, space, motion, ih, sup_assoc]
    | some a => simp only [List.cons_append, space, motion, ih, Submodule.map_sup, map_mul]

theorem space_prefix (u w : List (Option X)) :
    space g v u ≤ space g v (u ++ w) := by
  rw [space_append]
  exact le_sup_left

theorem size_append_le (u w : List (Option X)) :
    size g v (u ++ w) ≤ size g v u + size g v w := by
  unfold size
  rw [space_append]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    (space g v u) ((space g v w).map (motion g u).toLinearMap)
  rw [LinearEquiv.finrank_map_eq] at hd
  exact (Nat.le_add_right _ _).trans hd.le

theorem survives_append_le (u w : List (Option X)) :
    survives g v (u ++ w) ≤ survives g v u := by
  by_cases h : v ∈ space g v u
  · simp [survives, flag, h, space_prefix g v u w h]
  · simpa [survives, flag, h] using survives_le_one g v (u ++ w)

end LiouvilleProblem.Tensor
