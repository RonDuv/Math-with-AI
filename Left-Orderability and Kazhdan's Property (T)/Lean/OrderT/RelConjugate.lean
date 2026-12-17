import OrderT.RelUnitary
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Conjugacy relations and the joint fixed space. -/

set_option autoImplicit false

noncomputable section
namespace OrderT.Rel

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Iso" => H ≃ₗᵢ[ℂ] H
local notation "Op" => H →L[ℂ] H

def joint (U V : Iso) : Submodule ℂ H := ((U : Op) - 1).ker ⊓ ((V : Op) - 1).ker

instance joint_complete [CompleteSpace H] (U V : Iso) : CompleteSpace (joint U V) := by
  have h : IsClosed (joint U V : Set H) :=
    (((U : Op) - 1).isClosed_ker).inter (((V : Op) - 1).isClosed_ker)
  exact h.completeSpace_coe

theorem joint_mem (U V : Iso) (x : H) : x ∈ joint U V ↔ U x = x ∧ V x = x := by
  change (U x - x = 0 ∧ V x - x = 0) ↔ _
  rw [sub_eq_zero, sub_eq_zero]

theorem pow_fix (S : Iso) {x : H} (h : S x = x) (n : ℕ) : (S ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply, h, ih]

theorem map_pow (T : Op) (S : Iso) (h : ∀ x, T (S x) = S (T x))
    (n : ℕ) (x : H) : T ((S ^ n) x) = (S ^ n) (T x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply, mul_apply, ih, h]

theorem intertwine (T A B : Iso) (h : T⁻¹ * A * T = B) (x : H) :
    A (T x) = T (B x) := by
  rw [← h, mul_apply, mul_apply, apply_inv]

theorem joint_shear (U V W : Iso) (n : ℕ)
    (hu : ∀ x, U (W x) = W (U ((V ^ n) x))) (hv : ∀ x, V (W x) = W (V x))
    (x : H) : W x ∈ joint U V ↔ x ∈ joint U V := by
  rw [joint_mem, joint_mem, hu, hv, W.injective.eq_iff, W.injective.eq_iff]
  constructor
  · rintro ⟨hx, hy⟩
    rw [pow_fix V hy n] at hx
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨by rw [pow_fix V hy n, hx], hy⟩

theorem joint_swap (U V R : Iso)
    (hu : ∀ x, U (R x) = R (V x)) (hv : ∀ x, V (R x) = R (U x))
    (x : H) : R x ∈ joint U V ↔ x ∈ joint U V := by
  rw [joint_mem, joint_mem, hu, hv, R.injective.eq_iff, R.injective.eq_iff, and_comm]

theorem square_shear (U V W : Iso)
    (hu : ∀ x, U (W x) = W (U ((V ^ 4) x))) (hv : ∀ x, V (W x) = W (V x)) :
    (∀ x, U ((W ^ 2) x) = (W ^ 2) (U ((V ^ 8) x))) ∧
    (∀ x, V ((W ^ 2) x) = (W ^ 2) (V x)) := by
  have h4 (x : H) : (V ^ 4) (W x) = W ((V ^ 4) x) :=
    (map_pow W V (fun y => (hv y).symm) 4 x).symm
  constructor
  · intro x
    rw [sq_apply, sq_apply, hu, h4, hu, show (8 : ℕ) = 4 + 4 by rfl, pow_add, mul_apply]
  · intro x
    rw [sq_apply, sq_apply, hv, hv]


/-- The conjugate of a projection or any other bounded operator. -/
def twist (W : Iso) (T : Op) : Op :=
  (W⁻¹ : Iso).toLinearIsometry.toContinuousLinearMap ∘L T ∘L (W : Op)

theorem twist_apply (W : Iso) (T : Op) (x : H) : W (twist W T x) = T (W x) :=
  apply_inv _ _

theorem twisted_intertwine (W A B : Iso) (T : Op)
    (h : ∀ x, A (W x) = W (B x)) (hT : ∀ x, T (A x) = A (T x))
    (x : H) : twist W T (B x) = B (twist W T x) := by
  apply W.injective
  rw [twist_apply, ← h, hT, ← h, twist_apply]

theorem twist_commutes (U V W : Iso) (T : Op) (n : ℕ)
    (hu : ∀ x, U (W x) = W (U ((V ^ n) x))) (hv : ∀ x, V (W x) = W (V x))
    (hU : ∀ x, T (U x) = U (T x)) (hV : ∀ x, T (V x) = V (T x)) :
    (∀ x, twist W T (U x) = U (twist W T x)) ∧
    (∀ x, twist W T (V x) = V (twist W T x)) := by
  have hv' := twisted_intertwine W V V T hv hV
  refine ⟨?_, hv'⟩
  intro x
  obtain ⟨y, rfl⟩ := (V ^ n).surjective x
  have h := twisted_intertwine W U (U * V ^ n) T hu hU y
  rw [mul_apply, mul_apply, ← map_pow _ _ hv'] at h
  exact h

end OrderT.Rel
