import KLP.Haar.Action
import KLP.Haar.Quotient

/-! Borel structures used for Haar integration. These instances are opt-in. -/

open MeasureTheory Topology TopologicalSpace
open scoped QuotientGroup

set_option autoImplicit false
noncomputable section

namespace KLP.Haar.Borel

scoped instance ambientMeasurable (d : ℕ) : MeasurableSpace (G d) := borel _
scoped instance ambientBorel (d : ℕ) : BorelSpace (G d) := ⟨rfl⟩
scoped instance ambientLocallyCompact (d : ℕ) : LocallyCompactSpace (G d) :=
  locallyCompact_G d
scoped instance ambientSecondCountable (d : ℕ) : SecondCountableTopology (G d) := by
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

scoped instance rotationSecondCountable (d : ℕ) : SecondCountableTopology (rotations d) :=
  (IsEmbedding.subtypeVal (p := fun g : G d => g ∈ rotations d)).secondCountableTopology
scoped instance positiveSecondCountable (d : ℕ) : SecondCountableTopology (positive d) :=
  (IsEmbedding.subtypeVal (p := fun g : G d => g ∈ positive d)).secondCountableTopology

scoped instance rotationMeasurable (d : ℕ) : MeasurableSpace (rotations d) := borel _
scoped instance rotationBorel (d : ℕ) : BorelSpace (rotations d) := ⟨rfl⟩
scoped instance positiveMeasurable (d : ℕ) : MeasurableSpace (positive d) := borel _
scoped instance positiveBorel (d : ℕ) : BorelSpace (positive d) := ⟨rfl⟩
scoped instance positiveLocallyCompact (d : ℕ) : LocallyCompactSpace (positive d) :=
  (positive_closed d).locallyCompactSpace

scoped instance flagMeasurable (d : ℕ) : MeasurableSpace (Flags d) := borel _
scoped instance flagBorel (d : ℕ) : BorelSpace (Flags d) := ⟨rfl⟩
scoped instance flagCompact (d : ℕ) : CompactSpace (Flags d) := flags_compact d
scoped instance flagHausdorff (d : ℕ) : T2Space (Flags d) := flags_t2 d

end KLP.Haar.Borel
