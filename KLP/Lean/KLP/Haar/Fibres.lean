import KLP.Haar.Period

/-! Integration over the positive triangular fibres and the KP chart. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E]

theorem support_fibre {f : G d → E} (k : rotations d) :
    Function.support (fun v : positive d => f (k.val * v.val)) ⊆ pPart '' tsupport f := by
  intro v hv
  exact ⟨_, subset_tsupport _ hv, pPart_mul k v⟩

theorem compact_fibre {f : G d → E} (hc : HasCompactSupport f) (k : rotations d) :
    HasCompactSupport (fun v : positive d => f (k.val * v.val)) :=
  .of_support_subset_isCompact (IsCompact.image hc (continuous_pPart d)) (support_fibre k)

theorem continuous_fibre {f : G d → E} (hf : Continuous f) (k : rotations d) :
    Continuous (fun v : positive d => f (k.val * v.val)) :=
  hf.comp (continuous_const.mul continuous_subtype_val)

variable [NormedSpace ℝ E]

theorem continuous_fibre_integral {f : G d → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun k : rotations d => ∫ v : positive d, f (k.val * v.val) ∂rightP d) := by
  have hm := continuous_parametric_integral_of_continuous (μ := rightP d)
    (f := fun (k : rotations d) (v : positive d) => f (k.val * v.val))
    (hf.comp (coordinates d).continuous) (IsCompact.image hc (continuous_pPart d))
  exact hm.congr (fun k => setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv =>
    Classical.byContradiction fun hn => hv (support_fibre k hn))

theorem integral_kp {f : G d → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ x, f x ∂haarG d) =
      ∫ k : rotations d, ∫ v : positive d, f (k.val * v.val) ∂rightP d ∂rotationHaar d := by
  rw [integral_haarG]
  exact integral_prod _ ((hf.comp (coordinates d).continuous).integrable_of_hasCompactSupport
    (hc.comp_homeomorph (coordinates d)))

theorem integral_period_kp (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {f : G d → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ z, period Γ f z ∂dz Γ) = (covol Γ)⁻¹ •
      ∫ k : rotations d, ∫ v : positive d, f (k.val * v.val) ∂rightP d ∂rotationHaar d := by
  rw [integral_period Γ hf hc, integral_kp hf hc]

theorem integral_rightP_right (p : positive d) (f : positive d → E) :
    (∫ v, f (v * p) ∂rightP d) = ∫ v, f v ∂rightP d := by
  have hm : MeasurableEmbedding (· * p) := (Homeomorph.mulRight p).measurableEmbedding
  rw [← hm.integral_map, (measurePreserving_mul_right (rightP d) p).map_eq]

end KLP.Haar
