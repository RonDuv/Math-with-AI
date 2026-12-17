import KLP.Prefix.FibreMass
import KLP.Prefix.Simultaneous

/-! Common chart bound with arbitrary fixed nonnegative compact weights. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)] {A : Cutoffs Γ}
    {R L C r D M : ℝ} {w : Walk Γ R L}
    {n : ℕ} {S : Finset (G 7)} {J : Finset Cell} {X : Cell → Chart A}
    {χ : Weighting P} {ξ : Weighting (G 7)} {f : Z Γ → ℝ}

def Weighting.massSq (χ : Weighting P) := ∫ u, χ.val u ^ 2 ∂rightP 7

theorem Weighting.massSq_nonneg (χ : Weighting P) : 0 ≤ χ.massSq :=
  integral_nonneg fun _ => sq_nonneg _

theorem Weighting.massSq_int (χ : Weighting P) :
    Integrable (fun u => χ.val u ^ 2) (rightP 7) := by
  simp_rw [sq]
  exact (χ.cont.mul χ.cont).integrable_of_hasCompactSupport (χ.compact.mul_right (f' := χ.val))

def Ordinary (w : Walk Γ R L) (n : ℕ) (S : Finset (G 7)) (r D : ℝ)
    (J : Finset Cell) (X : Cell → Chart A) (M : ℝ) (χ : Weighting P) (ξ : Weighting (G 7))
    (f : Z Γ → ℝ) :=
  ∀ (k : K) (B : Cell), B ∈ J → ∀ u : P, ‖(X B).val (k.val*u.val)‖ ≤
    ∑ g ∈ active R r D B k S, w.term n g k * (χ.val u * (M * ξ.average f (act g⁻¹ k)))

theorem Ordinary.majorizes (h : Ordinary w n S r D J X M χ ξ f) :
    Majorizes w n S r D J X (fun _ x => χ.massSq * (M * ξ.average f x)^2) := by
  intro k B hB
  refine ⟨fun g u => χ.val u * (M * ξ.average f (act g⁻¹ k)),
    h k B hB, fun g _ => ?_, fun g _ => ?_⟩
  · simp_rw [mul_pow]
    exact χ.massSq_int.mul_const _
  · simp_rw [mul_pow, integral_mul_const]
    exact le_rfl


theorem Ordinary.bound (h : Ordinary w n S r D J X M χ ξ f)
    (hp : Packing Γ C) (hr : 1 ≤ 28*R*r) (hS : S ⊆ w.products n)
    (hf : Continuous f)
    {V W : ℝ} (hs : ∑ g ∈ S, w.square n g ≤ V)
    (hI : (∫ x, ξ.average f x ^ 2 ∂rotationHaar 7) ≤ W) :
    (∑ B ∈ J, ‖(X B).vector‖^2) ≤ (covol Γ)⁻¹ * overlapCost C R r D *
      (V * (χ.massSq * (M^2 * W))) := by
  refine h.majorizes.bound hp hr hS (continuous_cap
    (continuous_const.mul ((continuous_const.mul (ξ.continuous_average hf)).pow 2))
      (fun _ => mul_nonneg χ.massSq_nonneg (sq_nonneg _))) hs ?_
  simp_rw [mul_pow, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (sq_nonneg _)) χ.massSq_nonneg

structure Amount (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    (ξ : Weighting (G 7)) (W : ℝ) : Prop where
  nonneg : 0 ≤ W
  bound : ∀ F : C(Z Γ, ℂ), (∫ x, ξ.average (fun z => ‖F z‖) x ^ 2 ∂rotationHaar 7)
    ≤ W * ‖asL2 Γ F‖^2

theorem amount (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    (ξ : Weighting (G 7)) : ∃ W, Amount Γ ξ W := by
  obtain ⟨W,hW,h⟩ := ξ.bound Γ
  exact ⟨W,hW,h⟩

theorem Ordinary.norm_bound {F : C(Z Γ, ℂ)}
    (h : Ordinary w n S r D J X M χ ξ (fun z => ‖F z‖))
    (hp : Packing Γ C) (hr : 1 ≤ 28*R*r) (hS : S ⊆ w.products n)
    {V W : ℝ} (hs : ∑ g ∈ S, w.square n g ≤ V) (hW : Amount Γ ξ W) :
    (∑ B ∈ J, ‖(X B).vector‖^2) ≤
      ((covol Γ)⁻¹ * χ.massSq * W) * overlapCost C R r D * V * (M * ‖asL2 Γ F‖)^2 := by
  exact (h.bound hp hr hS F.continuous.norm hs (hW.bound F)).trans_eq (by ring)

end KLP.Prefix
