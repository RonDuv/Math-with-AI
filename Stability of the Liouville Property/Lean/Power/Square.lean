import Problem

/-!
Squaring a finite law amounts to multiplying its two copies in the real
group algebra. A holding atom ensures that every old generator survives.
-/

open scoped BigOperators
open Finset
set_option autoImplicit false

namespace LiouvilleProblem

noncomputable section
variable {G : Type} [Group G] {μ : G →₀ ℝ}

/-- Law of the product of two independent increments with law `μ`. -/
def squareLaw (μ : G →₀ ℝ) : G →₀ ℝ :=
  (MonoidAlgebra.ofCoeff μ * MonoidAlgebra.ofCoeff μ).coeff

theorem squareLaw_apply (μ : G →₀ ℝ) (g : G) :
    squareLaw μ g = ∑ s ∈ μ.support, μ s * μ (s⁻¹ * g) :=
  MonoidAlgebra.coeff_mul_apply_left (MonoidAlgebra.ofCoeff μ) (MonoidAlgebra.ofCoeff μ) g

theorem squareLaw_apply_right (μ : G →₀ ℝ) (g : G) :
    squareLaw μ g = ∑ t ∈ μ.support, μ (g * t⁻¹) * μ t :=
  MonoidAlgebra.coeff_mul_apply_right (MonoidAlgebra.ofCoeff μ) (MonoidAlgebra.ofCoeff μ) g

theorem squareLaw_sum (μ : G →₀ ℝ) (f : G → ℝ) :
    (∑ g ∈ (squareLaw μ).support, squareLaw μ g * f g) =
    ∑ s ∈ μ.support, μ s * ∑ t ∈ μ.support, μ t * f (s * t) := by
  change Finsupp.liftAddHom (fun g => AddMonoidHom.mulRight (f g)) (squareLaw μ) = _
  simp only [squareLaw, MonoidAlgebra.mul_def,
    MonoidAlgebra.coeff_finsuppSum, MonoidAlgebra.coeff_single, map_finsuppSum,
    Finsupp.liftAddHom_apply_single]
  simp [Finsupp.sum, mul_sum, mul_assoc]

theorem squareLaw_nonneg (hμ : Admissible μ) (g : G) : 0 ≤ squareLaw μ g := by
  rw [squareLaw_apply]
  exact sum_nonneg fun s _ => mul_nonneg (hμ.1 s) (hμ.1 _)

theorem squareLaw_mul_pos (hμ : Admissible μ) {x y : G}
    (hx : 0 < μ x) (hy : 0 < μ y) : 0 < squareLaw μ (x * y) := by
  rw [squareLaw_apply]
  have h := single_le_sum (s := μ.support)
    (f := fun s => μ s * μ (s⁻¹ * (x * y)))
    (fun s _ => mul_nonneg (hμ.1 s) (hμ.1 _)) (Finsupp.mem_support_iff.mpr hx.ne')
  simpa only [inv_mul_cancel_left] using lt_of_lt_of_le (mul_pos hx
    (show 0 < μ (x⁻¹ * (x * y)) by simpa using hy)) h

theorem squareLaw_pos (hμ : Admissible μ) (h1 : 0 < μ 1) {x : G}
    (hx : 0 < μ x) : 0 < squareLaw μ x := by
  simpa using squareLaw_mul_pos hμ hx h1

theorem squareLaw_inv (hμ : Admissible μ) (g : G) :
    squareLaw μ g⁻¹ = squareLaw μ g := by
  rw [squareLaw_apply, squareLaw_apply_right]
  have hinv (s : G) (hs : s ∈ μ.support) : s⁻¹ ∈ μ.support := by
    rwa [Finsupp.mem_support_iff, hμ.2.2.1, ← Finsupp.mem_support_iff]
  refine sum_bij (fun s _ => s⁻¹) hinv (fun _ _ _ _ h => inv_injective h)
    (fun t ht => ⟨t⁻¹, hinv t ht, inv_inv t⟩) ?_
  intro s _
  rw [← mul_inv_rev, hμ.2.2.1, hμ.2.2.1, inv_inv, mul_comm]

theorem admissible_squareLaw (hμ : Admissible μ) (h1 : 0 < μ 1) :
    Admissible (squareLaw μ) := by
  refine ⟨squareLaw_nonneg hμ, ?_, squareLaw_inv hμ, ?_⟩
  · simpa [hμ.2.1] using squareLaw_sum μ (fun _ => 1)
  · apply top_unique
    rw [← hμ.2.2.2]
    apply Subgroup.closure_mono
    intro s hs
    have hp := lt_of_le_of_ne (hμ.1 s) (Finsupp.mem_support_iff.mp hs).symm
    exact Finsupp.mem_support_iff.mpr (squareLaw_pos hμ h1 hp).ne'

theorem harmonic_squareLaw (μ : G →₀ ℝ) (f : G → ℝ)
    (hf : ∀ x, f x = ∑ s ∈ μ.support, μ s * f (x * s)) (x : G) :
    f x = ∑ s ∈ (squareLaw μ).support, squareLaw μ s * f (x * s) := by
  rw [squareLaw_sum μ (fun s => f (x * s)), hf x]
  exact sum_congr rfl fun s _ => congrArg (μ s * ·) (by simpa only [mul_assoc] using hf (x * s))

end
end LiouvilleProblem
