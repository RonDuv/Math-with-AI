import Problem
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! The literal rotation condition defines a compact subgroup. Its Haar probability
pushes forward to a smooth reference in the exact sense of `Problem.lean`. -/

open Set MeasureTheory Topology TopologicalSpace
open scoped ENNReal QuotientGroup

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

theorem rotation_iff_matrix (k : G d) : Rotation k ↔ k.val.transpose * k.val = 1 := by
  rw [← Matrix.ext_iff]
  simp only [Rotation, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]

theorem rotation_iff_inverse (k : G d) : Rotation k ↔ k.transpose = k⁻¹ := by
  rw [rotation_iff_matrix, ← mul_eq_one_iff_eq_inv]
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun a : G d => a.val) h

/-- SO(d) as a subgroup of the determinant-one matrices. -/
def rotations (d : ℕ) : Subgroup (G d) where
  carrier := {k | Rotation k}
  one_mem' := by
    apply (rotation_iff_matrix _).mpr
    change (1 : Matrix (Fin d) (Fin d) ℝ).transpose * 1 = 1
    simp
  mul_mem' := by
    intro a b ha hb
    apply (rotation_iff_inverse _).mpr
    have he : (a * b).transpose = b.transpose * a.transpose := by
      apply Subtype.ext
      exact Matrix.transpose_mul a.val b.val
    rw [he, (rotation_iff_inverse _).mp ha, (rotation_iff_inverse _).mp hb, mul_inv_rev]
  inv_mem' := by
    intro a ha
    apply (rotation_iff_inverse _).mpr
    rw [inv_inv, ← (rotation_iff_inverse _).mp ha]
    rfl

@[simp] theorem mem_rotations (k : G d) : k ∈ rotations d ↔ Rotation k := Iff.rfl

theorem rotations_closed (d : ℕ) : IsClosed (rotations d : Set (G d)) := by
  have hval : Continuous (fun k : G d => k.val) := continuous_subtype_val
  have hset : (rotations d : Set (G d)) = {k : G d | k.val.transpose * k.val = 1} :=
    Set.ext fun k => rotation_iff_matrix k
  rw [hset]
  exact isClosed_eq (hval.matrix_transpose.mul hval) continuous_const

theorem rotation_entry_le {k : G d} (hk : Rotation k) (i j : Fin d) :
    |k i j| ≤ 1 := by
  have hj := hk j j
  rw [ite_eq_left rfl] at hj
  rw [← sq_le_one_iff_abs_le_one, sq]
  exact (Finset.single_le_sum (f := fun r => k r j * k r j)
    (fun r _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_eq hj

theorem rotations_compact (d : ℕ) : IsCompact (rotations d : Set (G d)) := by
  let K : Set (Matrix (Fin d) (Fin d) ℝ) := (Icc (-1 : ℝ) 1).matrix
  have hc : IsCompact K := isCompact_Icc.matrix
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hc).of_isClosed_subset
    (rotations_closed d) ?_
  intro k hk
  exact Set.mem_matrix.mpr (fun i j => abs_le.mp (rotation_entry_le hk i j))

instance rotationsCompactSpace (d : ℕ) : CompactSpace (rotations d) :=
  isCompact_iff_compactSpace.mp (rotations_compact d)

/-- The homogeneous projection k ↦ kB. -/
def flagProj (k : rotations d) : Flags d := QuotientGroup.mk (k : G d)

theorem continuous_flagProj (d : ℕ) : Continuous (flagProj (d := d)) :=
  QuotientGroup.continuous_mk.comp continuous_subtype_val

local instance (d : ℕ) : MeasurableSpace (rotations d) := borel _
local instance (d : ℕ) : BorelSpace (rotations d) := ⟨rfl⟩
local instance (d : ℕ) : MeasurableSpace (Flags d) := borel _

/-- Haar normalized on the whole compact subgroup. -/
def rotationHaar (d : ℕ) : BorelMeasure (rotations d) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (rotations d))

theorem rotationHaar_univ (d : ℕ) : rotationHaar d univ = 1 :=
  Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (rotations d)))

instance rotationHaar_isHaar (d : ℕ) : (rotationHaar d).IsHaarMeasure := by
  unfold rotationHaar
  infer_instance

def reference (d : ℕ) : BorelMeasure (Flags d) := (rotationHaar d).map flagProj

theorem reference_apply {A : Set (Flags d)} (hA : isBorel A) :
    reference d A = rotationHaar d (flagProj ⁻¹' A) :=
  Measure.map_apply (continuous_flagProj d).borel_measurable hA

theorem reference_smooth (d : ℕ) : SmoothReference (reference d) := by
  refine ⟨?_, ?_⟩
  · rw [reference_apply MeasurableSet.univ, preimage_univ, rotationHaar_univ]
  intro k hk A hA
  have hB : isBorel (pulled k A) :=
    (continuous_const_smul (T := Flags d) k).borel_measurable hA
  rw [reference_apply hB, reference_apply hA]
  exact measure_preimage_mul (rotationHaar d) (⟨k, hk⟩ : rotations d) (flagProj ⁻¹' A)

end KLP.Haar
