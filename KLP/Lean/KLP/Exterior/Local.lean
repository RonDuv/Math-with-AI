import KLP.Exterior.Opposite
import KLP.Exterior.Contraction
import KLP.Haar.UnipotentHaar

/-! The exact opposite flag attached to the normalized triangular factor.
Good images under the inverse are close to this flag. -/
open KLP.Haar
noncomputable section
namespace KLP.Exterior

def chart (x : K) (v : NCoords 7) : K := x * act (unipotent v).val reversal

def inverseCoord (g : G 7) (x : K) : NCoords 7 := invN 7 (nAfter (cocycle g x))

theorem chart_continuous (x : K) : Continuous (chart x) := by
  have hv : Continuous (fun v : NCoords 7 => (unipotent v).val) :=
    continuous_subtype_val.comp (continuous_unipotent 7)
  have hu : Continuous (fun v : NCoords 7 => (unipotent v).val * reversal.val) :=
    hv.mul continuous_const
  have ht := (continuous_kPart 7).comp hu
  exact continuous_const.mul ht

theorem inverseCoord_continuous (g : G 7) : Continuous (inverseCoord g) := by
  have ht := (continuous_nAfter 7).comp (continuous_cocycle g)
  exact (invN 7).continuous.comp ht

theorem inverse_factor (g : G 7) (x : K) :
    g⁻¹ * (act g x * reversal).val =
      x.val * ((unipotent (inverseCoord g x)).val * reversal.val) *
        (a (reverse (sigma g x))).val := by
  have he : g⁻¹ * (act g x).val = x.val * (cocycle g x).val⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← act_factor, mul_inv_cancel_right]
  have hp : (cocycle g x).val⁻¹ =
      (unipotent (inverseCoord g x)).val * (a (-sigma g x)).val := by
    rw [inverseCoord,unipotent_invN,a_neg,Subgroup.coe_inv,Subgroup.coe_inv,
      ← mul_inv_rev,← Subgroup.coe_mul,sigma,a_nAfter]
  rw [Subgroup.coe_mul,← mul_assoc,he,hp,mul_assoc,mul_assoc,reversal_diag]
  simp only [mul_assoc]

theorem inverse_act_chart (g : G 7) (x : K) :
    act g⁻¹ (act g x * reversal) = chart x (inverseCoord g x) := by
  rw [act,inverse_factor,kPart_mul_right,kPart_mul_left]
  rfl

theorem inverse_sigma_chart (g : G 7) (x : K) :
    sigma g⁻¹ (act g x * reversal) =
      sigma (unipotent (inverseCoord g x)).val reversal + reverse (sigma g x) := by
  rw [sigma,cocycle,inverse_factor,pPart_mul_right,pPart_mul_left,weight_mul,weight_a]
  rfl

theorem inverse_defect_le (g : G 7) (x : K) (i : Index) :
    kappa g⁻¹ i - sigma g⁻¹ (act g x * reversal) i ≤ kappa g i.rev - sigma g x i.rev := by
  rw [kappa_inv, inverse_sigma_chart, Pi.add_apply]
  exact sub_le_sub le_rfl (le_add_of_nonneg_left (opposite_expansion _ _))

theorem opposite_le_defect (g : G 7) (x : K) (i : Index) :
    sigma (unipotent (inverseCoord g x)).val reversal i ≤
      kappa g i.rev - sigma g x i.rev := by
  have h := sigma_le_kappa g⁻¹ (act g x * reversal) i
  rw [kappa_inv,inverse_sigma_chart,Pi.add_apply] at h
  exact le_sub_iff_add_le.mpr h

theorem gap_inverse (g : G 7) {s : ℝ}
    (hs : ∀ j l, j < l → s ≤ height (kappa g) j - height (kappa g) l) :
    ∀ j l, j < l → s ≤ height (kappa g⁻¹) j - height (kappa g⁻¹) l := by
  intro j l hjl
  rw [show kappa g⁻¹ = reverse (kappa g) from funext (kappa_inv g),
    height_reverse,height_reverse,height_neg,height_neg,neg_sub_neg]
  exact hs _ _ (Fin.rev_lt_rev.mpr hjl)

theorem inverse_good_chart_dist (g : G 7) (x : K) {s b : ℝ}
    (hs : ∀ j l, j < l → s ≤ height (kappa g) j - height (kappa g) l)
    (hb : ∀ i, kappa g i - sigma g x i ≤ b)
    {y : K} (hy : y ∈ good g⁻¹) :
    flagDist (act g⁻¹ y) (chart x (inverseCoord g x)) ≤ 24 * Real.exp (b-s) := by
  rw [← inverse_act_chart]
  refine (act_dist_le _ (gap_inverse _ hs) y _ hy
    (fun i => (inverse_defect_le g x i).trans (hb _))).trans ?_
  rw [add_sub_assoc,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (flagDist_le y _) (by positivity)).trans_eq (by ring)

end KLP.Exterior
