import KLP.Haar.Jacobian
import KLP.Haar.Transfer
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The forward transfer operator on rotations. Once a uniform bound on its iterated
second moments is supplied for a generating finite law, the exact negative answer follows. -/

open MeasureTheory
open scoped ENNReal QuotientGroup KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

variable {d : ℕ}

/-- Density after pushing forward by one generator. -/
def pushDensity (g : G d) (f : rotations d → ℝ) (k : rotations d) : ℝ :=
  (jacobian g k).toReal * f (act g⁻¹ k)

theorem continuous_pushDensity (g : G d) {f : rotations d → ℝ} (hf : Continuous f) :
    Continuous (pushDensity g f) :=
  (continuous_jacobian_real g).mul (hf.comp (continuous_act g⁻¹))

theorem pushDensity_comp (g h : G d) (f : rotations d → ℝ) :
    pushDensity (g * h) f = pushDensity g (pushDensity h f) := by
  funext k
  simp only [pushDensity, jacobian_mul, ENNReal.toReal_mul, mul_inv_rev, act_mul, mul_assoc]

/-- Finite-law transfer at zero tilt. -/
def transfer (S : Finset (G d)) (p : G d → ℝ≥0∞) (f : rotations d → ℝ)
    (k : rotations d) : ℝ :=
  ∑ g ∈ S, (p g).toReal * pushDensity g f k

theorem continuous_transfer (S : Finset (G d)) (p : G d → ℝ≥0∞)
    {f : rotations d → ℝ} (hf : Continuous f) : Continuous (transfer S p f) :=
  continuous_finsetSum _ fun g _ => continuous_const.mul (continuous_pushDensity g hf)

/-- The forward orbit of the constant-one density on rotations. -/
def density (S : Finset (G d)) (p : G d → ℝ≥0∞) : ℕ → rotations d → ℝ
  | 0 => fun _ => 1
  | n + 1 => transfer S p (density S p n)

theorem continuous_density (S : Finset (G d)) (p : G d → ℝ≥0∞) (n : ℕ) :
    Continuous (density S p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_transfer S p ih

theorem density_nonneg (S : Finset (G d)) (p : G d → ℝ≥0∞) (n : ℕ) (k : rotations d) :
    0 ≤ density S p n k := by
  induction n generalizing k with
  | zero => exact zero_le_one
  | succ n ih =>
    exact Finset.sum_nonneg fun g _ => mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (ih (act g⁻¹ k)))

theorem integrable_rotation {f : rotations d → ℝ} (hf : Continuous f) :
    Integrable f (rotationHaar d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_density_sq (S : Finset (G d)) (p : G d → ℝ≥0∞) (n : ℕ) :
    Integrable (fun k => density S p n k ^ 2) (rotationHaar d) :=
  integrable_rotation ((continuous_density S p n).pow 2)

variable (Γ : Subgroup (G d)) [DiscreteTopology Γ] [CompactSpace (G d ⧸ Γ)]

include Γ in
theorem setIntegral_pushDensity (g : G d) (f : rotations d → ℝ)
    {U : Set (rotations d)} (hU : isBorel U) :
    ∫ k in U, pushDensity g f k ∂rotationHaar d =
      ∫ k in act g ⁻¹' U, f k ∂rotationHaar d := by
  have hme : MeasurableEmbedding (act g) := (actHomeomorph g).measurableEmbedding
  have htop : ∀ᵐ k ∂(rotationHaar d).restrict U, jacobian g k < ∞ :=
    .of_forall fun k => (jacobian_ne_top _ _).lt_top
  calc
    ∫ k in U, pushDensity g f k ∂rotationHaar d =
        ∫ k in U, f (act g⁻¹ k) ∂(rotationHaar d).withDensity (jacobian g) :=
      (setIntegral_withDensity_eq_setIntegral_toReal_smul
        (jacobian_measurable g) htop (fun k => f (act g⁻¹ k)) hU).symm
    _ = _ := by
      rw [← map_act Γ g, hme.setIntegral_map]
      simp only [← act_mul, inv_mul_cancel, act_one]

include Γ in
theorem density_forward (S : Finset (G d)) (p : G d → ℝ≥0∞) :
    IntegralForward S p (density S p) := by
  intro n U hU
  have hi (g : G d) :
      Integrable (fun k => (p g).toReal * pushDensity g (density S p n) k)
        ((rotationHaar d).restrict U) :=
    (integrable_rotation (continuous_const.mul
      (continuous_pushDensity g (continuous_density S p n)))).restrict
  rw [density]
  unfold transfer
  rw [integral_finsetSum _ (fun g _ => hi g)]
  exact Finset.sum_congr rfl fun g _ => by
    rw [integral_const_mul, setIntegral_pushDensity Γ _ _ hU]

theorem negative_of_density_bound {S : Finset (G d)} {p : G d → ℝ≥0∞}
    (hd : 3 ≤ d) (hLaw : Law Γ S p) {C : ℝ}
    (hb : ∀ n, ∫ k, density S p n k ^ 2 ∂rotationHaar d ≤ C) : ¬ Question :=
  negative_of_rotation_integral_sq hd (lattice_of_compact Γ) hLaw rfl (density_forward Γ S p)
    (fun n => (continuous_density S p n).aestronglyMeasurable) (integrable_density_sq S p) hb

end KLP.Haar
