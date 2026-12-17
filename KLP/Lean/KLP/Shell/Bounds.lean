import KLP.Shell.Norm

/-! One constant for uniform one-step estimates. -/
open KLP.Haar KLP.Exterior MeasureTheory Filter
open scoped ENNReal QuotientGroup KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

variable {Γ : Subgroup (G 7)} {R L A B C P : ℝ}

structure Bounds (w : Walk Γ R L) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  lower : 1 ≤ C * w.M
  upper : w.M ≤ C
  moment : ∀ k : rotations 7, ∑ g ∈ w.S, w.p g * Real.exp (dIn g k / 8) ≤ C
  angular : ∀ k : rotations 7, ∑ g ∈ w.S, w.p g * (jacobian g k).toReal ≤ C
  inner : ∀ (b : Weight 7) (D : ℝ), C ≤ D → ‖b-center R‖ + D ≤ L/2 →
    (D/L)^6 ≤ C * ∑ g ∈ w.patchSet b D, w.p g

namespace Bounds

variable {w : Walk Γ R L} (h : Bounds w C)
include h

theorem pos : 0 < C := zero_lt_one.trans_le h.one_le

theorem envelope_bound (g : G 7) :
    w.p g ≤ C * (L ^ 6)⁻¹ * Real.exp (-delta (kappa g)) := by
  rw [Walk.p, div_le_iff₀ w.M_pos]
  refine (ψ_le _ _ _ _).trans ?_
  have hn := le_mul_of_one_le_left
    (show 0 ≤ (L ^ 6)⁻¹ * Real.exp (-delta (kappa g)) by positivity) h.lower
  convert hn using 1
  ring

end Bounds

namespace Walk
variable (w : Walk Γ R L)

theorem sum_divisor (S : Finset (G 7)) (f : G 7 → ℝ) :
    (∑ g ∈ S, w.p g * f g) * w.M = ∑ g ∈ S, ψ kappa R L g * f g := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [p, mul_right_comm, div_mul_cancel₀ _ w.M_pos.ne']

theorem normalized_sum_le (hC : Covering Γ A B) (hL : 2*A ≤ L) (hP : 1 ≤ P)
    (f : G 7 → ℝ) (hf : ∑ g ∈ w.S, ψ kappa R L g * f g ≤ P) :
    ∑ g ∈ w.S, w.p g * f g ≤ 64 * B * P := by
  rw [← mul_le_mul_iff_left₀ w.M_pos, sum_divisor]
  refine hf.trans ?_
  linarith [mul_le_mul_of_nonneg_right (w.lower_M hC hL) (zero_le_one.trans hP)]

theorem patch_lower (hC : Covering Γ A B) (hP : Packing Γ P) {b : Weight 7} {D : ℝ}
    (hD : A ≤ D) (h : ‖b-center R‖ + D ≤ L/2) :
    (D/L)^6 ≤ B * P * ∑ g ∈ w.patchSet b D, w.p g := by
  have hn := mul_le_mul_of_nonneg_left (w.upper_M hP) hC.pos.le
  have hs := mul_le_mul_of_nonneg_right hn
    (Finset.sum_nonneg (s := w.patchSet b D) fun g _ => w.p_nonneg g)
  refine le_trans (w.inner_sum hC hD h) (le_trans ?_ hs)
  rw [mul_assoc]
  apply le_of_eq
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun g _ => (mul_div_cancel₀ _ w.M_pos.ne').symm)

theorem controlled (hC : Covering Γ A B) (hP : Packing Γ P) (hL : 2*A ≤ L)
    (hA : A ≤ C) (hB : 64 * B * P ≤ C) (hP' : P ≤ C) : Bounds w C := by
  have h1 := hP.one_le
  have h2 : 64 * B ≤ C := (le_mul_of_one_le_right
    (mul_nonneg (by norm_num) hC.pos.le) h1).trans hB
  refine ⟨h1.trans hP', (w.lower_M hC hL).trans (mul_le_mul_of_nonneg_right h2 w.M_pos.le),
    (w.upper_M hP).trans hP', fun k => ?_, fun k => ?_, fun b D hD h => ?_⟩
  · exact (w.normalized_sum_le hC hL h1 _ (w.upper_moment hP k)).trans hB
  · exact (w.normalized_sum_le hC hL h1 _ (w.raw_output hP k)).trans hB
  · exact (w.patch_lower hC hP (hA.trans hD) h).trans (mul_le_mul_of_nonneg_right
      ((show B*P ≤ 64*B*P by nlinarith [hC.pos]).trans hB)
      (Finset.sum_nonneg fun g _ => w.p_nonneg g))

end Walk

theorem exists_bounds (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R L : ℝ}, C ≤ L → ∀ w : Walk Γ R L, Bounds w C := by
  obtain ⟨A,B,hC⟩ := exists_covering Γ
  obtain ⟨P,hP⟩ := exists_packing Γ
  let C := max (2*A) (max P (64*B*P))
  have h1 : 2*A ≤ C := le_max_left _ _
  have h2 : P ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 64*B*P ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨C,hP.one_le.trans h2, fun hl w =>
    w.controlled hC hP (h1.trans hl) (by linarith [hC.one_le]) h3 h2⟩

end KLP.Shell
