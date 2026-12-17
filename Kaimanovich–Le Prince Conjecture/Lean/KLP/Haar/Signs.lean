import KLP.Haar.Parabolic
import KLP.Haar.Rotations

/-! Upper triangular rotations are the determinant-one diagonal signs. -/

open Set Topology
open scoped QuotientGroup

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

/-- The stabilizer of the standard flag inside the rotation group. -/
def signs (d : ℕ) : Subgroup (rotations d) := (parabolic d).comap (rotations d).subtype

theorem mem_signs (k : rotations d) :
    k ∈ signs d ↔ ∀ i j : Fin d, i ≠ j → (k : G d) i j = 0 := by
  change (k : G d) ∈ parabolic d ↔ _
  constructor
  · intro h i j hij
    rcases hij.lt_or_gt with ht | ht
    · have hi := (parabolic d).inv_mem h
      rw [← (rotation_iff_inverse _).mp k.property] at hi
      exact (mem_parabolic _).mp hi j i ht
    · exact (mem_parabolic _).mp h i j ht
  · intro h
    exact (mem_parabolic _).mpr fun i j hij => h i j hij.ne'

theorem diagonal_sign {k : rotations d} (hk : k ∈ signs d) (i : Fin d) :
    (k : G d) i i = 1 ∨ (k : G d) i i = -1 := by
  change (k : G d) ∈ parabolic d at hk
  have h := diagonal_mul ((parabolic d).inv_mem hk) hk i
  rw [inv_mul_cancel, ← (rotation_iff_inverse _).mp k.property] at h
  apply mul_self_eq_one_iff.mp
  exact h.symm.trans (Matrix.one_apply_eq i)

instance signsFinite (d : ℕ) : Finite (signs d) := by
  let f (k : signs d) : Set (Fin d) := {i | (k.val : G d) i i = 1}
  refine Finite.of_injective f ?_
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change (a.val : G d) i j = (b.val : G d) i j
  by_cases h : i = j
  · subst j
    have hiff : (a.val : G d) i i = 1 ↔ (b.val : G d) i i = 1 :=
      show i ∈ f a ↔ i ∈ f b by rw [hab]
    by_cases ha : (a.val : G d) i i = 1
    · exact ha.trans (hiff.mp ha).symm
    exact ((diagonal_sign a.property i).resolve_left ha).trans
      ((diagonal_sign b.property i).resolve_left (mt hiff.mpr ha)).symm
  · rw [(mem_signs _).mp a.property i j h, (mem_signs _).mp b.property i j h]

theorem rotation_positive_eq_one {k : G d} (hk : Rotation k) (hp : k ∈ positive d) :
    k = 1 := by
  let a : rotations d := ⟨k, hk⟩
  have ha : a ∈ signs d := hp.1
  apply Subtype.ext
  ext i j
  change (a : G d) i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq]
    exact (diagonal_sign ha i).resolve_right
      (ne_of_gt ((neg_neg_of_pos zero_lt_one).trans (hp.2 i)))
  · rw [(mem_signs _).mp ha i j h, Matrix.one_apply_ne h]

end KLP.Haar
