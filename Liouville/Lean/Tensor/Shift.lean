import Tensor.Collisions
import Tensor.Block
import Mathlib.LinearAlgebra.StdBasis

/-! Translation of a coordinate basis on a finite group. Fresh positions
put the corresponding interval spaces in direct sum. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

open Classical

variable {G X Y A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module F A]
    {n : ℕ}

def basisVec (x : G) : G → F := Pi.basisFun F G x

omit [AddCommGroup G] in
theorem basisVec_ne (x : G) : basisVec x ≠ 0 := (Pi.basisFun F G).ne_zero x

def shift (x : G) : Aut (G → F) where
  toFun := fun f z => f (z-x)
  invFun := fun f z => f (z+x)
  left_inv := by intro f; funext z; simp
  right_inv := by intro f; funext z; simp
  map_add' := by intro f g; rfl
  map_smul' := by intro c f; rfl

@[simp] theorem shift_basis (x y : G) : shift x (basisVec y) = basisVec (x+y) := by
  ext z
  simp [shift, basisVec, Pi.basisFun_apply, Pi.single_apply, sub_eq_iff_eq_add', add_comm]

section
omit [Fintype G]
@[simp] theorem shift_zero : shift (0 : G) = 1 := by
  ext f z
  simp [shift]

theorem shift_add (x y : G) : shift (x+y) = shift x * shift y := by
  ext f z
  simp [shift, sub_add_eq_sub_sub]

theorem shift_neg (x : G) : shift (-x) = (shift x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← shift_add, neg_add_cancel, shift_zero]

theorem products_shift (z : Fin n → G) (i : Fin (n+1)) :
    products (fun j => shift (z j)) i = shift (position z i) := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi]
  | succ n ih =>
    refine Fin.cases (by simp) ?_ i
    intro j
    have he : position z j.succ = z 0 + position (fun i : Fin n => z i.succ) j := by
      unfold position
      rw [List.ofFn_succ, Fin.val_succ, List.take_succ_cons, List.sum_cons]
    rw [products_tail, he, shift_add, ih]

end

theorem position_independent (z : Fin n → G) (s : Finset (Fin (n+1)))
    (h : ∀ i ∈ s, ¬duplicate z i) :
    LinearIndependent F (fun i : s => basisVec (position z i.val)) :=
  (Pi.basisFun F G).linearIndependent.comp _ (injective_fresh z s h)

variable (g : X → Aut A) (h : Y → Aut A) (k : Y → G) (a : A)

def padAction := lift g h (shift ∘ k)

variable [FiniteDimensional F A]

theorem kept_pad (y : Fin n → Y) (u : Fin (n+1) → LowerWord X)
    (s : Finset (Fin (n+1))) (hs : ∀ i ∈ s, ¬duplicate (k ∘ y) i) :
    (∑ i ∈ s, size g a (u i)) ≤
      size (padAction g h k) (a ⊗ₜ[F] basisVec (0:G)) (assemble y u) := by
  let U := fun i => (space g a (u i)).map (past g h y u i).toLinearMap
  let W := space (padAction g h k) (a ⊗ₜ[F] basisVec (0:G)) (assemble y u)
  have hh (i : Fin (n+1)) (_ : i ∈ s) (x : A) (hx : x ∈ U i) :
      x ⊗ₜ[F] basisVec (position (k ∘ y) i) ∈ W := by
    obtain ⟨x,hx,rfl⟩ := hx
    have hm := lift_member g h (shift ∘ k) a (basisVec (0:G)) y u i x hx
    change past g h y u i x ⊗ₜ[F] products (fun j => shift ((k ∘ y) j)) i (basisVec 0) ∈ W at hm
    rw [products_shift (k ∘ y), shift_basis, add_zero] at hm
    exact hm
  have hr := padded_rank s (fun i => basisVec (position (k ∘ y) i)) U W hh
    (position_independent _ _ hs)
  simp only [U, LinearEquiv.finrank_map_eq] at hr
  exact hr

theorem pad_cost (y : Fin n → Y) (u : Fin (n+1) → LowerWord X) :
    (∑ i, (size g a (u i) : ℝ)) ≤
      (size (padAction g h k) (a ⊗ₜ[F] basisVec (0:G)) (assemble y u) : ℝ) +
      (∑ i, flag (duplicate (k ∘ y) i) * (writes (u i) : ℝ)) := by
  let s := Finset.univ.filter fun i => ¬duplicate (k ∘ y) i
  have hk := kept_pad g h k a y u s (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine le_trans ?_ (add_le_add (Nat.cast_le.mpr hk) le_rfl)
  unfold s
  rw [Nat.cast_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : duplicate (k ∘ y) i
  · simpa [flag,hi] using (Nat.cast_le (α := ℝ)).mpr (size_le g a (u i))
  · simp [flag,hi]

end LiouvilleProblem.Tensor
