import KLP.Moving.Leading
import KLP.Haar.KernelIntegral
import KLP.Exterior.Local

/-! Two exact parameterizations of an individual prefix term. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Spectral KLP.Prefix
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

def upper (g : G 7) (k : K) : positive 7 :=
  unipotent (nAfter (outputP g k))

theorem upper_weight (g : G 7) (k : K) : weight (upper g k) = 0 :=
  weight_unipotent _

theorem continuous_upper (g : G 7) : Continuous (upper g) :=
  (continuous_unipotent _).comp ((continuous_nAfter _).comp (continuous_outputP g))

theorem outputP_input (g : G 7) (k : K) :
    outputP g k = cocycle g (act g⁻¹ k) := by
  simpa only [inv_inv, outputP] using (cocycle_inverse g⁻¹ k).symm

theorem upper_inv (g : G 7) (k : K) :
    unipotent (inverseCoord g (act g⁻¹ k)) = (upper g k)⁻¹ := by
  rw [inverseCoord, unipotent_invN, upper, outputP_input]

theorem upper_factor (g : G 7) (k : K) :
    a (tOut g k) * upper g k = outputP g k := by
  rw [tOut, ← weight_outputP, upper, a_nAfter]

theorem output_defect (g : G 7) (k : K) :
    defect (outputP g k) = dOut g k := by
  exact (dOut_proj g k).trans rfl

theorem out_in (g : G 7) (k : K) : dIn g (act g⁻¹ k) = dOut g k := by
  rw [dIn, dOut, tOut_input]

def endPoint (g x : G 7) (p : positive 7) := g⁻¹ * (x * p.val)

theorem endpoint_eq (g : G 7) (k : K) (u p : positive 7) :
    endPoint g (k.val*u.val) p = (act g⁻¹ k).val * (offset g k u * p).val :=
  offset_identity _ _ _ _

theorem end_k (g x : G 7) (p : positive 7) :
    kPart (endPoint g x p) = act g⁻¹ (kPart x) := by
  conv_lhs => rw [← factor x, endpoint_eq, kPart_mul]

theorem end_p (g x : G 7) (p : positive 7) :
    pPart (endPoint g x p) = offset g (kPart x) (pPart x) * p := by
  conv_lhs => rw [← factor x, endpoint_eq, pPart_mul]


theorem time_end (g x : G 7) (p : positive 7) :
    tOut g (kPart x) =
    weight (pPart x) + weight p - weight (pPart (endPoint g x p)) := by
  rw [end_p, offset, weight_mul, weight_mul, weight_inv, weight_outputP, tOut]
  abel

theorem sigma_end (s g x : G 7) (p : positive 7) :
    sigma s (act g⁻¹ (kPart x)) =
    weight (pPart (s * endPoint g x p)) - weight (pPart (endPoint g x p)) := by
  rw [← end_k g x p]
  conv_rhs => enter [1]; rw [← factor (endPoint g x p), ← mul_assoc, pPart_mul_right, weight_mul]
  rw [add_sub_cancel_right]
  rfl

theorem increment_factor (g x : G 7) (p : positive 7) :
    p.val = adjust (pPart x) (tOut g (kPart x)) *
      (upper g (kPart x) * pPart (endPoint g x p)).val := by
  rw [end_p, adjust, Subgroup.coe_mul, ← mul_assoc, mul_assoc (pPart x).val⁻¹,
    ← Subgroup.coe_mul, upper_factor, offset]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left,
    inv_mul_cancel_left]

theorem end_shift (g x : G 7) (p : positive 7) (r : G 7) :
    endPoint g (x*r) p = endPoint g x p * (p.val⁻¹ * r * p.val) := by
  simp only [endPoint, mul_assoc, mul_inv_cancel_left]

theorem end_projection {Γ : Subgroup (G 7)} {g : G 7} (hg : g ∈ Γ)
    (x : G 7) (p : positive 7) :
    invProj Γ (endPoint g x p) = invProj Γ (x*p.val) :=
  invProj_smul (⟨g⁻¹, Γ.inv_mem hg⟩ : Γ) _

end KLP.Moving
