import KLP.Haar.ProfileIntegral
import KLP.Haar.KernelSupport
import KLP.Haar.ZTopology

/-! Integrating out the increment gives a separated kernel. Averaging the
target with respect to dz is exactly a rank-one operator. -/

open Set MeasureTheory Topology
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}


namespace Cutoffs

variable {Γ : Subgroup (G d)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
variable (C : Cutoffs Γ) {τ : positive d →* ℂ} {w : G d → ℝ}

theorem integral_kernel (hτ : Continuous τ) (hw : Continuous w)
    (hc : HasCompactSupport w) (hbi : BiRotation w) (z y : Z Γ) :
    (∫ p, C.kernel τ w z p y ∂rightP d) =
      averageFactor Γ τ w * C.base τ z * C.returnWeight τ y := by
  obtain ⟨k, u, hx⟩ := C.exists_rep z
  let b := reprZ Γ y
  let hfin := finite_translates Γ (isCompact_singleton (x := b)) C.compact_ξ
  let s := hfin.toFinset
  have hz (γ : Γ) (hγ : γ ∉ s) : C.ξ (γ • b) = 0 := by
    by_contra hn
    exact hγ (hfin.mem_toFinset.mpr ⟨b, mem_singleton _, subset_tsupport _ hn⟩)
  have he (p : positive d) :
      period Γ (C.repWeight w (k.val * u.val) p) y =
        ∑ γ ∈ s, C.repWeight w (k.val * u.val) p (γ • b) := by
    refine tsum_eq_sum (s := s) (f := fun γ => C.repWeight w (k.val * u.val) p (γ • b))
      fun γ hγ => ?_
    simp only [repWeight, hz γ hγ, Complex.ofReal_zero, mul_zero]
  have hv : C.returnWeight τ y = ∑ γ ∈ s, τ (pPart (γ • b)) * C.ξ (γ • b) := by
    refine tsum_eq_sum (s := s) (f := fun γ => τ (pPart (γ • b)) * (C.ξ (γ • b) : ℂ))
      fun γ hγ => ?_
    rw [hz γ hγ, Complex.ofReal_zero, mul_zero]
  have hi (γ : Γ) (_ : γ ∈ s) :
      Integrable (fun p => τ p * C.repWeight w (k.val * u.val) p (γ • b)) (rightP d) :=
    C.integrable_repWeight hτ hw hc hbi k u _
  simp only [hx.kernel_eq, localKernel, he, base, hx.J_eq, hv, pPart_mul,
    mul_assoc (C.sourceWeight u)]
  rw [integral_const_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum s hi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => C.integral_repWeight τ hbi k u _

/-- Averaging the target variable, with no change in the source. -/
def averaged (τ : positive d →* ℂ) (w : G d → ℝ) (F : Z Γ → ℂ) (z : Z Γ) : ℂ :=
  ∫ p, ∫ y, C.kernel τ w z p y * F y ∂dz Γ ∂rightP d

theorem averaged_swap (hτ : Continuous τ) (hw : Continuous w)
    (hc : HasCompactSupport w) {F : Z Γ → ℂ} (hF : Continuous F) (z : Z Γ) :
    C.averaged τ w F z = ∫ y, (∫ p, C.kernel τ w z p y ∂rightP d) * F y ∂dz Γ := by
  have hm : Continuous (fun v : positive d × Z Γ => C.kernel τ w z v.1 v.2 * F v.2) :=
    ((C.continuous_kernel hτ hw).comp (continuous_const.prodMk continuous_id)).mul
      (hF.comp continuous_snd)
  obtain ⟨B, hB, hs⟩ := C.kernel_compact τ hc
  have hk : HasCompactSupport (fun v : positive d × Z Γ =>
      C.kernel τ w z v.1 v.2 * F v.2) := by
    apply HasCompactSupport.of_support_subset_isCompact (hB.prod isCompact_univ)
    intro v hv
    exact ⟨hs z v.1 v.2 (left_ne_zero_of_mul hv), mem_univ _⟩
  simp only [← integral_mul_const]
  exact integral_integral_swap_of_hasCompactSupport (f := fun p y =>
    C.kernel τ w z p y * F y) hm hk

theorem averaged_rank (hτ : Continuous τ) (hw : Continuous w)
    (hc : HasCompactSupport w) (hbi : BiRotation w)
    {F : Z Γ → ℂ} (hF : Continuous F) (z : Z Γ) :
    C.averaged τ w F z = averageFactor Γ τ w * C.base τ z * C.ell τ F := by
  rw [C.averaged_swap hτ hw hc hF, C.ell_eq hτ hF]
  simp only [C.integral_kernel hτ hw hc hbi, mul_assoc, integral_const_mul]

end Cutoffs
end KLP.Haar
