import KLP.Haar.HaarG

/-! The quotient model for the lift. A point represented by x is x⁻¹Γ, so
multiplication of x on the right by g becomes the left action of g⁻¹. -/

open Set MeasureTheory Topology TopologicalSpace
open scoped ENNReal QuotientGroup KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

abbrev Z (Γ : Subgroup (G d)) := G d ⧸ Γ

namespace Borel
scoped instance zMeasurable (Γ : Subgroup (G d)) : MeasurableSpace (Z Γ) := borel _
scoped instance zBorel (Γ : Subgroup (G d)) : BorelSpace (Z Γ) := ⟨rfl⟩
end Borel

variable {Γ : Subgroup (G d)}

def zAct (z : Z Γ) (g : G d) : Z Γ := g⁻¹ • z

@[simp] theorem zAct_one (z : Z Γ) : zAct z 1 = z := by simp [zAct]

theorem zAct_mul (z : Z Γ) (g h : G d) : zAct z (g * h) = zAct (zAct z g) h := by
  rw [zAct, mul_inv_rev, mul_smul]
  rfl

theorem invProj_mul (Γ : Subgroup (G d)) (x g : G d) :
    invProj Γ (x * g) = zAct (invProj Γ x) g := by
  rw [invProj, mul_inv_rev]
  rfl

theorem continuous_zAct (Γ : Subgroup (G d)) :
    Continuous (fun x : Z Γ × G d => zAct x.1 x.2) := continuous_snd.inv.smul continuous_fst

theorem invProj_quotient (Γ : Subgroup (G d)) : IsQuotientMap (invProj Γ) :=
  (QuotientGroup.isQuotientMap_mk Γ).comp (Homeomorph.inv _).isQuotientMap

theorem invProj_surjective (Γ : Subgroup (G d)) : Function.Surjective (invProj Γ) :=
  (invProj_quotient Γ).surjective

theorem invProj_measurable (Γ : Subgroup (G d)) : Measurable (invProj Γ) :=
  (continuous_invProj Γ).measurable

theorem invProj_eq_iff {x y : G d} :
    invProj Γ x = invProj Γ y ↔ ∃ γ : Γ, x = γ • y := by
  constructor
  · intro h
    exact ⟨⟨x * y⁻¹, invProj_eq.mp h⟩, (inv_mul_cancel_right x y).symm⟩
  · rintro ⟨γ, rfl⟩
    exact invProj_smul _ _

structure Domain (Γ : Subgroup (G d)) where
  carrier : Set (G d)
  hull : Set (G d)
  compact : IsCompact hull
  sub : carrier ⊆ hull
  measurable : MeasurableSet carrier
  reps : ∀ x : G d, ∃! γ : Γ, γ • x ∈ carrier

variable (Γ) [DiscreteTopology Γ]

theorem subgroup_countable : Countable Γ := separableSpace_iff_countable.mp inferInstance

variable [CompactSpace (Z Γ)]

def domain : Domain Γ := Classical.choice (by
  obtain ⟨D, K, hK, hDK, hD, hrep⟩ := exists_fundamental_set Γ
  exact ⟨⟨D, K, hK, hDK, hD, hrep⟩⟩)

theorem domain_fundamental : IsFundamentalDomain Γ (domain Γ).carrier (haarG d) :=
  .mk' (domain Γ).measurable.nullMeasurableSet (domain Γ).reps

theorem domain_pos : haarG d (domain Γ).carrier ≠ 0 := by
  let _ := subgroup_countable Γ
  let _ := haarG_haar Γ
  exact (domain_fundamental Γ).measure_ne_zero (NeZero.ne _)

theorem domain_finite : haarG d (domain Γ).carrier ≠ ∞ :=
  ((measure_mono (domain Γ).sub).trans_lt (domain Γ).compact.measure_lt_top).ne

def covol (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (Z Γ)] : ℝ :=
  (haarG d (domain Γ).carrier).toReal

theorem covol_pos : 0 < covol Γ := ENNReal.toReal_pos (domain_pos Γ) (domain_finite Γ)

def dz : Measure (Z Γ) :=
  (haarG d (domain Γ).carrier)⁻¹ •
    ((haarG d).restrict (domain Γ).carrier).map (invProj Γ)

theorem dz_apply (A : Set (Z Γ)) (hA : MeasurableSet A) :
    dz Γ A = (haarG d (domain Γ).carrier)⁻¹ * haarG d (invProj Γ ⁻¹' A ∩ (domain Γ).carrier) := by
  rw [dz, smul_apply, smul_eq_mul, Measure.map_apply (invProj_measurable Γ) hA,
    Measure.restrict_apply (invProj_measurable Γ hA)]

instance dz_probability : IsProbabilityMeasure (dz Γ) where
  measure_univ := by
    rw [dz_apply Γ _ MeasurableSet.univ, preimage_univ, univ_inter,
      ENNReal.inv_mul_cancel (domain_pos Γ) (domain_finite Γ)]

instance dz_invariant : SMulInvariantMeasure (G d) (Z Γ) (dz Γ) where
  measure_preimage_smul g A hA := by
    let _ := subgroup_countable Γ
    let _ := haarG_haar Γ
    let _ := haarG_right Γ
    have hg := (continuous_const_smul (T := Z Γ) g).measurable hA
    rw [dz_apply Γ _ hg, dz_apply Γ A hA]
    have hh : invProj Γ ⁻¹' ((fun x : Z Γ => g • x) ⁻¹' A) =
        (· * g⁻¹) ⁻¹' (invProj Γ ⁻¹' A) := by
      ext x
      simp only [mem_preimage, invProj_mul, zAct, inv_inv]
    have hi (γ : Γ) : (fun x => γ • x) ⁻¹' (invProj Γ ⁻¹' ((fun x : Z Γ => g • x) ⁻¹' A)) =
        invProj Γ ⁻¹' ((fun x : Z Γ => g • x) ⁻¹' A) := by
      ext x
      simp only [mem_preimage, invProj_smul]
    rw [(domain_fundamental Γ).measure_set_eq (fundamental_preimage_mul_right _
      (domain Γ).measurable (domain Γ).reps g⁻¹) (invProj_measurable Γ hg) hi, hh,
      ← preimage_inter, measure_preimage_mul_right]

theorem zAct_preserving (g : G d) :
    MeasurePreserving (fun z => zAct z g) (dz Γ) (dz Γ) := measurePreserving_smul g⁻¹ _

theorem integral_dz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z Γ → E} (hf : Continuous f) :
    (∫ z, f z ∂dz Γ) = (covol Γ)⁻¹ • ∫ x in (domain Γ).carrier, f (invProj Γ x) ∂haarG d := by
  rw [dz, integral_smul_measure, ENNReal.toReal_inv,
    integral_map (invProj_measurable Γ).aemeasurable hf.aestronglyMeasurable]
  rfl

end KLP.Haar
