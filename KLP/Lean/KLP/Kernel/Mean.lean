import KLP.Kernel.ZBound
import KLP.Kernel.PShift

/-! Averaging and centering a target on the probability quotient. -/

open KLP.Haar MeasureTheory Set
open scoped KLP.Haar.Borel ComplexConjugate ComplexInnerProductSpace

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]

def unitVec : ZL2 Γ := asL2 Γ 1

def mean : ZL2 Γ →L[ℂ] ℂ := innerSL ℂ (unitVec Γ)

def demean : ZL2 Γ →L[ℂ] ZL2 Γ :=
  ContinuousLinearMap.id ℂ (ZL2 Γ) - (mean Γ).smulRight (unitVec Γ)

theorem unitVec_ae : ∀ᵐ z ∂dz Γ, unitVec Γ z = 1 := asL2_ae Γ 1

theorem unitVec_norm : ‖unitVec Γ‖ ≤ 1 :=
  (norm_asL2_le (1 : C(Z Γ, ℂ))).trans
    ((ContinuousMap.norm_le _ zero_le_one).mpr fun z => by simp)

theorem mean_eq (v : ZL2 Γ) : mean Γ v = ∫ z, v z ∂dz Γ := by
  change ⟪unitVec Γ, v⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [unitVec_ae Γ] with z hz
  simp only [hz, RCLike.inner_apply', map_one, one_mul]

theorem mean_asL2 (f : C(Z Γ, ℂ)) : mean Γ (asL2 Γ f) = ∫ z, f z ∂dz Γ := by
  rw [mean_eq]
  exact integral_congr_ae (asL2_ae _ _)

@[simp] theorem mean_unitVec : mean Γ (unitVec Γ) = 1 := by
  rw [mean_eq, integral_congr_ae (unitVec_ae Γ)]
  simp

theorem mean_le (v : ZL2 Γ) : ‖mean Γ v‖ ≤ ‖v‖ :=
  (norm_inner_le_norm (𝕜 := ℂ) (unitVec Γ) v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (unitVec_norm Γ))

theorem translate_unitVec (g : G 7) : translate Γ g (unitVec Γ) = unitVec Γ := by
  rw [unitVec, translate_asL2]
  congr 1

theorem mean_translate (g : G 7) (v : ZL2 Γ) :
    mean Γ (translate Γ g v) = mean Γ v := by
  have he := (translate Γ g).inner_map_map (unitVec Γ) v
  rw [translate_unitVec] at he
  exact he

theorem demean_apply (v : ZL2 Γ) :
    demean Γ v = v - mean Γ v • unitVec Γ := rfl

@[simp] theorem mean_demean (v : ZL2 Γ) : mean Γ (demean Γ v) = 0 := by
  rw [demean_apply, map_sub, map_smul, mean_unitVec, smul_eq_mul, mul_one, sub_self]

theorem demean_le (v : ZL2 Γ) : ‖demean Γ v‖ ≤ 2 * ‖v‖ := by
  rw [demean_apply, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (unitVec_norm Γ)).trans (mean_le Γ v)

theorem demean_translate (g : G 7) (v : ZL2 Γ) :
    demean Γ (translate Γ g v) = translate Γ g (demean Γ v) := by
  rw [demean_apply, demean_apply, map_sub, map_smul, mean_translate, translate_unitVec]

/-- Integration against a bounded function, continuous in that function. -/
def pairing (v : ZL2 Γ) : C(Z Γ, ℂ) →L[ℂ] ℂ :=
  (mean Γ).comp ((ContinuousLinearMap.apply ℂ (ZL2 Γ) v).comp (multiplier (dz Γ)))

theorem pairing_apply (v : ZL2 Γ) (f : C(Z Γ, ℂ)) :
    pairing Γ v f = mean Γ (multiplier (dz Γ) f v) := rfl

theorem pairing_bound (v : ZL2 Γ) (f : C(Z Γ, ℂ)) :
    ‖pairing Γ v f‖ ≤ ‖f‖ * ‖v‖ :=
  (mean_le Γ _).trans (multiplier_bound _ _ _)

theorem pairing_asL2 (v f : C(Z Γ, ℂ)) :
    pairing Γ (asL2 Γ v) f = ∫ z, f z * v z ∂dz Γ := by
  rw [pairing_apply, mean_eq]
  refine integral_congr_ae ?_
  filter_upwards [multiplier_ae (dz Γ) f (asL2 Γ v), asL2_ae Γ v] with z h1 h2
  rw [h1,h2]

theorem multiplier_unitVec (f : C(Z Γ, ℂ)) :
    multiplier (dz Γ) f (unitVec Γ) = asL2 Γ f := by
  apply Lp.ext
  filter_upwards [multiplier_ae (dz Γ) f (unitVec Γ), unitVec_ae Γ, asL2_ae Γ f]
    with z h1 h2 h3
  rw [h1,h2,h3,mul_one]

theorem translate_product (g : G 7) (f : C(Z Γ, ℂ)) (v : ZL2 Γ) :
    translate Γ g (multiplier (dz Γ) f v) =
      multiplier (dz Γ) (rightShiftZ g f) (translate Γ g v) := by
  apply Lp.ext
  have hm := (zAct_preserving Γ g).quasiMeasurePreserving
  filter_upwards [translate_ae Γ g (multiplier (dz Γ) f v), hm.ae (multiplier_ae (dz Γ) f v),
    translate_ae Γ g v, multiplier_ae (dz Γ) (rightShiftZ g f) (translate Γ g v)]
    with z h1 h2 h3 h4
  rw [h1,h2,h4,h3]
  rfl

end KLP.Kernel
