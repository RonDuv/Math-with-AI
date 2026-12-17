import KLP.Prefix.Cauchy

/-! Integrate at a fixed output frame, then sum over log-frequency cells
before discarding the common multiplicity bound. -/
open KLP.Haar KLP.Exterior KLP.Shell MeasureTheory
open scoped KLP.Haar.Borel Classical
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

abbrev P := positive 7

variable {Γ : Subgroup (G 7)} {R L C r D : ℝ} (w : Walk Γ R L)
  {S : Finset (G 7)} {n : ℕ}

/-- Time localization and the optional lower defect cutoff. -/
def admits (R r D : ℝ) (B : Cell) (k : K) (g : G 7) : Prop :=
  ‖rate R (tOut g k) - label B‖ ≤ r ∧ D ≤ dOut g k

def active (R r D : ℝ) (B : Cell) (k : K) (S : Finset (G 7)) :=
  S.filter (admits R r D B k)

theorem integrated (hp : Packing Γ C) (B : Cell) (k : K)
    (hr : 1 ≤ 28*R*r) (hS : S ⊆ w.products n)
    {X : P → ℂ} (hX : Integrable (fun u => ‖X u‖^2) (rightP 7))
    (V : G 7 → P → ℝ) (H : G 7 → ℝ)
    (hx : ∀ u, ‖X u‖ ≤ ∑ g ∈ active R r D B k S, w.term n g k * V g u)
    (hi : ∀ g ∈ active R r D B k S, Integrable (fun u => V g u ^ 2) (rightP 7))
    (hv : ∀ g ∈ active R r D B k S, ∫ u, V g u ^ 2 ∂rightP 7 ≤ H g) :
    (∫ u, ‖X u‖^2 ∂rightP 7) ≤ widthCost C R r D *
      ∑ g ∈ active R r D B k S, w.square n g * (jacobian g k).toReal * H g := by
  let E := active R r D B k S
  have hE : E ⊆ w.products n := (Finset.filter_subset _ _).trans hS
  have hj (g : G 7) (hg : g ∈ E) :=
    (hi g hg).const_mul (w.square n g * (jacobian g k).toReal)
  refine (integral_mono hX ((integrable_finsetSum E hj).const_mul (widthCost C R r D))
    (fun u => (pow_le_pow_left₀ (norm_nonneg _) (hx u) 2).trans
      (weighted w hp n B k hr hE (fun _ hg => (Finset.mem_filter.mp hg).2.1)
        (fun _ hg => (Finset.mem_filter.mp hg).2.2) (fun g => V g u)))).trans ?_
  rw [integral_const_mul, integral_finsetSum _ hj]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g hg => ?_)
    (widthCost_nonneg (zero_le_one.trans hp.one_le) _ _ _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hv g hg) (mul_nonneg (w.square_nonneg _ _) ENNReal.toReal_nonneg)


theorem sum_active (hr : 0 ≤ r) (R D : ℝ) (k : K) (J : Finset Cell)
    {f : G 7 → ℝ} (hf : ∀ g ∈ S, 0 ≤ f g) :
    (∑ B ∈ J, ∑ g ∈ active R r D B k S, f g)
      ≤ (2*r+1)^6 * ∑ g ∈ S, f g := by
  simp only [active, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf g hg)
  exact overlap (x := rate R (tOut g k)) hr (fun B hB => (Finset.mem_filter.mp hB).2.1)

def overlapCost (C R r D : ℝ) := widthCost C R r D * (2*r+1)^6

theorem overlapCost_nonneg (hC : 0 ≤ C) (R r D : ℝ) : 0 ≤ overlapCost C R r D :=
  mul_nonneg (widthCost_nonneg hC _ _ _) (by positivity)

theorem sum_integrated (hp : Packing Γ C) (k : K) (J : Finset Cell)
    (hr : 1 ≤ 28*R*r) (hS : S ⊆ w.products n)
    {X : Cell → P → ℂ} (hX : ∀ B ∈ J, Integrable (fun u => ‖X B u‖^2) (rightP 7))
    (H : G 7 → ℝ) (hH : ∀ g ∈ S, 0 ≤ H g)
    (hv : ∀ B ∈ J, ∃ V : G 7 → P → ℝ,
      (∀ u, ‖X B u‖ ≤ ∑ g ∈ active R r D B k S, w.term n g k * V g u) ∧
      (∀ g ∈ active R r D B k S, Integrable (fun u => V g u ^ 2) (rightP 7)) ∧
      ∀ g ∈ active R r D B k S, ∫ u, V g u ^ 2 ∂rightP 7 ≤ H g) :
    (∑ B ∈ J, ∫ u, ‖X B u‖^2 ∂rightP 7) ≤ overlapCost C R r D *
      ∑ g ∈ S, w.square n g * (jacobian g k).toReal * H g := by
  have hr' : 0 ≤ r := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg w.R_pos h]
  rw [overlapCost, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_active hr' R D k J (S := S)
    (f := fun g => w.square n g * (jacobian g k).toReal * H g)
    (fun g hg => mul_nonneg (mul_nonneg (w.square_nonneg _ _) ENNReal.toReal_nonneg) (hH g hg)))
    (widthCost_nonneg (zero_le_one.trans hp.one_le) _ _ _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B hB => ?_
  obtain ⟨V,hx,hi,hh⟩ := hv B hB
  exact integrated w hp B k hr hS (hX B hB) V H hx hi hh

end KLP.Prefix
