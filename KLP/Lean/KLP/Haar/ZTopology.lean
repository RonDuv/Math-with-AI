import KLP.Haar.Z

/-! Separation property of the compact quotient. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar.Borel

scoped instance zHausdorff {d : ℕ} (Γ : Subgroup (G d)) [DiscreteTopology Γ] : T2Space (Z Γ) := by
  apply (t2Space_iff_of_isOpenQuotientMap
    (QuotientGroup.isOpenQuotientMap_mk (N := Γ))).mpr
  simp only [QuotientGroup.eq]
  exact Subgroup.isClosed_of_discreteTopology.preimage (continuous_fst.inv.mul continuous_snd)

end KLP.Haar.Borel
