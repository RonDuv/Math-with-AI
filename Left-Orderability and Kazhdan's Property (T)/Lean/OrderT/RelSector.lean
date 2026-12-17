import OrderT.RelUnitary
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! A comparison space for two commuting displacement operators, obtained from the
positive part of a single self-adjoint operator. -/

set_option autoImplicit false

noncomputable section
namespace OrderT.Rel
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "Iso" => H ≃ₗᵢ[ℂ] H

/-- The subspace on which the positive part vanishes. -/
def cut (D : Op) : Submodule ℂ H := (D⁺).ker

instance cut_complete (D : Op) : CompleteSpace (cut D) :=
  (D⁺).isClosed_ker.completeSpace_coe

theorem cut_nonpos (D : Op) (hD : IsSelfAdjoint D) {x : H} (hx : x ∈ cut D) :
    RCLike.re ⟪D x, x⟫_ℂ ≤ 0 := by
  change D⁺ x = 0 at hx
  have hn := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.negPart_nonneg D)).re_inner_nonneg_left x
  calc
    _ = RCLike.re ⟪(D⁺ - D⁻) x, x⟫_ℂ := by rw [CFC.posPart_sub_negPart D hD]
    _ ≤ 0 := by
      rw [sub_apply, hx, zero_sub, inner_neg_left, map_neg]
      exact neg_nonpos.mpr hn

theorem cut_orth_le (D : Op) : (cut D)ᗮ ≤ cut (-D) := by
  intro x hx
  change (-D)⁺ x = 0
  rw [CFC.posPart_neg]
  have hn := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.negPart_nonneg D)).isSelfAdjoint.isSymmetric
  have hmem : ∀ y : H, D⁻ y ∈ cut D := by
    intro y
    change (D⁺ * D⁻) y = 0
    rw [CFC.posPart_mul_negPart]
    rfl
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact (hn (D⁻ x) x).symm.trans (hx _ (hmem _))

theorem cut_nonneg (D : Op) (hD : IsSelfAdjoint D) {x : H} (hx : x ∈ (cut D)ᗮ) :
    0 ≤ RCLike.re ⟪D x, x⟫_ℂ := by
  have h := cut_nonpos (-D) hD.neg (cut_orth_le D hx)
  rwa [neg_apply, inner_neg_left, map_neg, neg_nonpos] at h


theorem cut_maps (D T : Op) (hT : Commute D T) {x : H} (hx : x ∈ cut D) :
    T x ∈ cut D := by
  change D⁺ x = 0 at hx
  have h : Commute (D⁺) T := hT.cfcₙ_real (·⁺)
  change (D⁺ * T) x = 0
  rw [h.eq, mul_apply_eq_comp, hx, map_zero]

omit [CompleteSpace H] in
/-- A unitary preserving a closed subspace in both directions commutes with its projection. -/
theorem projection_equivariant (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (T : Iso) (hT : ∀ x : H, T x ∈ E ↔ x ∈ E) (v : H) :
    E.starProjection (T v) = T (E.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (hT _).mpr (E.starProjection_apply_mem _)
  intro w hw
  rw [← map_sub, T.inner_map_eq_flip]
  apply Submodule.starProjection_inner_eq_zero
  exact (hT _).mp ((T.apply_symm_apply w).symm ▸ hw)

/-- The operator with quadratic form equal to the squared displacement by U. -/
def energy (U : Iso) : Op := star ((U : Op) - 1) * ((U : Op) - 1)

theorem energy_sa (U : Iso) : IsSelfAdjoint (energy U) :=
  IsSelfAdjoint.star_mul_self _

theorem energy_form (U : Iso) (x : H) :
    RCLike.re ⟪energy U x,x⟫_ℂ = ‖U x - x‖ ^ 2 := by
  rw [energy, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  rfl

theorem energy_commute (U : Iso) (T : Op) (hT : ∀ x : H, T (U x) = U (T x)) :
    Commute (energy U) T := by
  have h : Commute (U : Op) T :=
    ContinuousLinearMap.ext fun x => (hT x).symm
  have hi : Commute (U.symm : Op) T := by
    apply ContinuousLinearMap.ext
    intro x
    change U.symm (T x) = T (U.symm x)
    apply U.injective
    rw [U.apply_symm_apply, ← hT, U.apply_symm_apply]
  rw [energy, star_sub, LinearIsometryEquiv.star_eq_symm, star_one]
  exact (hi.sub_left (Commute.one_left _)).mul_left (h.sub_left (Commute.one_left _))


abbrev sector (U V : Iso) := cut (energy U - energy V)

def lowOp (V : Iso) : Op :=
  energy V - ((1 / 64 : ℝ) : ℂ) • (1 : Op)

abbrev low (V : Iso) := cut (lowOp V)

theorem lowOp_sa (V : Iso) : IsSelfAdjoint (lowOp V) := by
  have ht : IsSelfAdjoint ((1 / 64 : ℝ) : ℂ) := by
    rw [isSelfAdjoint_iff]
    simp
  exact (energy_sa V).sub (ht.smul (IsSelfAdjoint.one _))

theorem lowOp_form (V : Iso) (x : H) :
    RCLike.re ⟪lowOp V x, x⟫_ℂ = ‖V x - x‖ ^ 2 - 1 / 64 * ‖x‖ ^ 2 := by
  rw [lowOp, sub_apply, inner_sub_left, map_sub, energy_form]
  change _ - RCLike.re ⟪((1 / 64 : ℝ) : ℂ) • x, x⟫_ℂ = _
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
  change _ - ((starRingEnd ℂ) ((1 / 64 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2).re = _
  simp
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem sector_bound (U V : Iso) {x : H} (hx : x ∈ sector U V) :
    ‖U x - x‖ ≤ ‖V x - x‖ := by
  have h := cut_nonpos _ ((energy_sa U).sub (energy_sa V)) hx
  rw [sub_apply, inner_sub_left, map_sub, energy_form, energy_form] at h
  exact le_of_sq_le_sq (sub_nonpos.mp h) (norm_nonneg _)

theorem sector_compl (U V : Iso) : (sector U V)ᗮ ≤ sector V U := by
  have h := cut_orth_le (energy U - energy V)
  rwa [neg_sub] at h

theorem low_bound (V : Iso) {x : H} (hx : x ∈ low V) :
    ‖V x - x‖ ≤ 1 / 8 * ‖x‖ := by
  have h := cut_nonpos _ (lowOp_sa V) hx
  rw [lowOp_form] at h
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h]

theorem high_bound (V : Iso) {x : H} (hx : x ∈ (low V)ᗮ) :
    ‖x‖ ≤ 8 * ‖V x - x‖ := by
  have h := cut_nonneg _ (lowOp_sa V) hx
  rw [lowOp_form] at h
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h]

theorem sector_maps (U V : Iso) (T : Op)
    (hU : ∀ x : H, T (U x) = U (T x))
    (hV : ∀ x : H, T (V x) = V (T x))
    {x : H} (hx : x ∈ sector U V) : T x ∈ sector U V :=
  cut_maps _ T ((energy_commute U T hU).sub_left (energy_commute V T hV)) hx

theorem low_maps (V : Iso) (T : Op) (hV : ∀ x : H, T (V x) = V (T x))
    {x : H} (hx : x ∈ low V) : T x ∈ low V :=
  cut_maps (lowOp V) T ((energy_commute V T hV).sub_left
    ((Commute.one_left T).smul_left _)) hx

omit [CompleteSpace H] in
theorem commute_apply {T U : Iso} (h : Commute T U) (x : H) :
    T (U x) = U (T x) :=
  congrArg (fun S : Iso => S x) h.eq

theorem sector_equiv (U V T : Iso) (hU : Commute T U) (hV : Commute T V) (x : H) :
    T x ∈ sector U V ↔ x ∈ sector U V := by
  constructor
  · intro hx
    have hy := sector_maps U V (T⁻¹ : Iso) (commute_apply hU.inv_left)
      (commute_apply hV.inv_left) hx
    change T⁻¹ (T x) ∈ sector U V at hy
    rwa [inv_apply] at hy
  · exact fun hx => sector_maps U V T (commute_apply hU) (commute_apply hV) hx

theorem low_equiv (V T : Iso) (hV : Commute T V) (x : H) :
    T x ∈ low V ↔ x ∈ low V := by
  constructor
  · intro hx
    have hy := low_maps V (T⁻¹ : Iso) (commute_apply hV.inv_left) hx
    change T⁻¹ (T x) ∈ low V at hy
    rwa [inv_apply] at hy
  · exact fun hx => low_maps V T (commute_apply hV) hx

theorem sector_projection (U V T : Iso) (hU : Commute T U) (hV : Commute T V) (x : H) :
    (sector U V).starProjection (T x) = T ((sector U V).starProjection x) :=
  projection_equivariant _ T (sector_equiv U V T hU hV) x

theorem low_projection (V T : Iso) (hV : Commute T V) (x : H) :
    (low V).starProjection (T x) = T ((low V).starProjection x) :=
  projection_equivariant _ T (low_equiv V T hV) x

end OrderT.Rel
