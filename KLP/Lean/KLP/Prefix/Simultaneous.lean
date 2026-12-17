import KLP.Prefix.Cap
import KLP.Prefix.Chart

/-! Simultaneous square bound for any finite family of compact chart
expressions with a common input majorant. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {A : Cutoffs Γ} {R L C r D : ℝ} {w : Walk Γ R L}
    {S : Finset (G 7)} {n : ℕ} {J : Finset Cell} {X : Cell → Chart A}
    {H : G 7 → K → ℝ}

def Majorizes (w : Walk Γ R L) (n : ℕ) (S : Finset (G 7)) (r D : ℝ)
    (J : Finset Cell) (X : Cell → Chart A) (H : G 7 → K → ℝ) : Prop :=
  ∀ (k : K) (B : Cell), B ∈ J → ∃ V : G 7 → P → ℝ,
    (∀ u : P, ‖(X B).val (k.val * u.val)‖ ≤
      ∑ g ∈ active R r D B k S, w.term n g k * V g u) ∧
    (∀ g ∈ active R r D B k S, Integrable (fun u => V g u ^ 2) (rightP 7)) ∧
    ∀ g ∈ active R r D B k S,
      ∫ u, V g u ^ 2 ∂rightP 7 ≤ H g (act g⁻¹ k)

theorem Majorizes.simultaneous (h : Majorizes w n S r D J X H)
    (hp : Packing Γ C) (hr : 1 ≤ 28*R*r) (hS : S ⊆ w.products n)
    (hH : ∀ g ∈ S, Cap (H g)) :
    (∑ B ∈ J, ‖(X B).vector‖^2) ≤ (covol Γ)⁻¹ * overlapCost C R r D *
      ∫ x, ∑ g ∈ S, w.square n g * H g x ∂rotationHaar 7 := by
  rw [Chart.sum_norm_sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left (integrate_cap w n
    (integrable_finsetSum J (fun B _ => integrable_rotation (X B).continuous_fiberSq))
    _ hH (fun k => ?_)) (inv_nonneg.mpr (covol_pos Γ).le)
  exact sum_integrated w hp k J hr hS
    (X := fun B u => (X B).val (k.val * u.val))
    (fun B _ => (X B).integrable_fiber k)
    (fun g => H g (act g⁻¹ k)) (fun g hg => (hH g hg).nonneg _) (h k)


theorem Majorizes.common {F : K → ℝ} (h : Majorizes w n S r D J X (fun _ => F))
    (hp : Packing Γ C) (hr : 1 ≤ 28*R*r) (hS : S ⊆ w.products n) (hF : Cap F) :
    (∑ B ∈ J, ‖(X B).vector‖^2) ≤ (covol Γ)⁻¹ * overlapCost C R r D *
      ((∑ g ∈ S, w.square n g) * ∫ x, F x ∂rotationHaar 7) := by
  refine (h.simultaneous hp hr hS (fun _ _ => hF)).trans_eq ?_
  simp_rw [← Finset.sum_mul, integral_const_mul]

theorem Majorizes.bound {F : K → ℝ} (h : Majorizes w n S r D J X (fun _ => F))
    (hp : Packing Γ C) (hr : 1 ≤ 28*R*r) (hS : S ⊆ w.products n) (hF : Cap F)
    {V W : ℝ} (hs : ∑ g ∈ S, w.square n g ≤ V) (hf : ∫ x, F x ∂rotationHaar 7 ≤ W) :
    (∑ B ∈ J, ‖(X B).vector‖^2) ≤ (covol Γ)⁻¹ * overlapCost C R r D * (V * W) := by
  have hn := (Finset.sum_nonneg fun g _ => w.square_nonneg n g).trans hs
  exact (h.common hp hr hS hF).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hs hf (integral_nonneg hF.nonneg) hn)
    (mul_nonneg (inv_nonneg.mpr (covol_pos Γ).le)
      (overlapCost_nonneg (zero_le_one.trans hp.one_le) _ _ _)))

end KLP.Prefix
