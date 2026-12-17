import KLP.Energy.Jensen
import KLP.Products.Size

/-! A simple coefficient bound by the value of the positive transfer
density at the maximizing output. -/
open KLP.Haar KLP.Exterior KLP.Scalar
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

theorem peak_exists (g : G 7) : ∃ k : K, tOut g k = kappa g := by
  obtain ⟨_,k,l,h⟩ := svd g
  refine ⟨act g l⁻¹, ?_⟩
  rw [tOut_act, sigma, cocycle]
  conv_lhs => rw [h, Subgroup.coe_inv, mul_inv_cancel_right, pPart_mul, weight_a]

namespace Walk
variable {Γ : Subgroup (G 7)} {R L C : ℝ} {w : Walk Γ R L}

theorem D_zero (w : Walk Γ R L) (n : ℕ) (k : K) :
    w.D n 0 k = ((∑ g ∈ w.products n, w.term n g k : ℝ) : ℂ) := by
  simp [D, wave_zero]

theorem term_sum (hb : Bounds w C) (n : ℕ) (k : K) :
    ∑ g ∈ w.products n, w.term n g k ≤ C ^ n := by
  have hn := D_bound hb n 0 k
  rw [D_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (Finset.sum_nonneg fun _ _ => w.term_nonneg _ _ _)] at hn
  exact hn

theorem peak (hb : Bounds w C) (n : ℕ) (g : G 7) (hg : g ∈ w.products n) :
    w.coeff n g * Real.exp (delta (kappa g)) ≤ C ^ n := by
  obtain ⟨k,hk⟩ := peak_exists g
  rw [← hk, tOut, ← jacobian_eq_exp]
  exact (Finset.single_le_sum (f := fun h => w.term n h k)
    (fun _ _ => w.term_nonneg _ _ _) hg).trans (term_sum hb n k)

end Walk
end KLP.Shell
