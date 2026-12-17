import KLP.Shell.Data
import KLP.Shell.Covering

/-! Uniform normalizing bounds and lower masses on every inner patch. -/
open KLP.Haar KLP.Exterior MeasureTheory Filter
open scoped ENNReal QuotientGroup KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Shell

variable {Γ : Subgroup (G 7)} {R L A B C : ℝ}

namespace Walk

variable (w : Walk Γ R L)

def patchSet (b : Weight 7) (D : ℝ) : Finset (G 7) :=
  w.S.filter (fun g => ‖kappa g - b‖ ≤ D)

theorem inner_bounds {b : Weight 7} {D : ℝ} (h : ‖b-center R‖ + D ≤ L/2)
    (g : G 7) (hg : ‖kappa g - b‖ ≤ D) : ‖kappa g - center R‖ ≤ L/2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ b _).trans ?_
  linarith

theorem patch_mem {b : Weight 7} {D : ℝ} (h : ‖b-center R‖ + D ≤ L/2)
    (g : G 7) (hg : g ∈ Γ) (hgb : ‖kappa g - b‖ ≤ D) : g ∈ w.patchSet b D := by
  refine Finset.mem_filter.mpr ⟨(w.support.support g).mpr ⟨hg,(ψ_pos _ _ w.L_pos g).mpr ?_⟩,hgb⟩
  exact lt_of_le_of_lt (inner_bounds h g hgb) (by linarith [w.L_pos])

theorem patch_eq {b : Weight 7} {D : ℝ} (h : ‖b-center R‖ + D ≤ L/2)
    (g : G 7) (hg : g ∈ w.patchSet b D) :
    ψ kappa R L g = (L ^ 6)⁻¹ * Real.exp (-delta (kappa g)) := by
  rw [ψ, window_one w.L_pos (inner_bounds h g (Finset.mem_filter.mp hg).2), mul_one]

theorem inner_sum (hC : Covering Γ A B) {b : Weight 7} {D : ℝ}
    (hD : A ≤ D) (h : ‖b-center R‖ + D ≤ L/2) :
    (D/L)^6 ≤ B * ∑ g ∈ w.patchSet b D, ψ kappa R L g := by
  have hb (i j : Fin 7) (hij : i < j) :
      2 * D ≤ height b i - height b j := by
    have h' := (regular_center w.R_pos.le).near b i j hij
    linarith [w.small,w.large,hC.one_le]
  have h1 := hC.bound b D hD hb _ (w.patch_mem h)
  rw [Finset.sum_congr rfl (w.patch_eq h), ← Finset.mul_sum]
  calc
    _ = (L ^ 6)⁻¹ * D ^ 6 := by rw [div_pow, div_eq_mul_inv, mul_comm]
    _ ≤ (L ^ 6)⁻¹ * (B * ∑ g ∈ w.patchSet b D, Real.exp (-delta (kappa g))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem lower_M (hC : Covering Γ A B) (hL : 2*A ≤ L) :
    1 ≤ 64 * B * w.M := by
  have h := w.inner_sum hC (b := center R) (D := L/2) (by linarith) (by simp)
  have hsub : ∑ g ∈ w.patchSet (center R) (L/2), ψ kappa R L g ≤ w.M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => ψ_nonneg _ _ _ _)
  have he : L / 2 / L = 1/2 := by field_simp [w.L_pos.ne']
  rw [he] at h
  linarith [mul_le_mul_of_nonneg_left hsub hC.pos.le]

theorem upper_moment (hP : Packing Γ C) (k : rotations 7) :
    ∑ g ∈ w.S, ψ kappa R L g * Real.exp (dIn g k / 8) ≤ C := by
  have hs (g : G 7) (hg : g ∈ w.S) :
      ‖sigma g k - center R‖ ≤ L + dIn g k := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (kappa g) _).trans ?_
    rw [norm_sub_rev, add_comm]
    exact add_le_add (w.shell g hg).le (dIn_dist g k)
  calc
    _ ≤ ∑ g ∈ w.S, (L ^ 6)⁻¹ * Real.exp (-delta (kappa g) + dIn g k / 8) := by
      refine Finset.sum_le_sum fun g _ => ?_
      rw [Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ψ_le _ _ _ _) (Real.exp_pos _).le
    _ ≤ C := by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (pow_pos w.L_pos _), mul_comm (L^6)]
      exact hP.input w.S w.mem k _ w.large hs

theorem upper_M (hP : Packing Γ C) : w.M ≤ C := by
  refine le_trans (Finset.sum_le_sum fun g _ => ?_) (w.upper_moment hP 1)
  apply le_mul_of_one_le_right (ψ_nonneg _ _ _ _)
  exact Real.one_le_exp_iff.mpr (div_nonneg (dIn_nonneg _ _) (by norm_num))

theorem raw_output (hP : Packing Γ C) (k : rotations 7) :
    ∑ g ∈ w.S, ψ kappa R L g * (jacobian g k).toReal ≤ C := by
  have hs (g : G 7) (hg : g ∈ w.S) :
      ‖tOut g k - center R‖ ≤ L + dOut g k := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (kappa g) _).trans ?_
    rw [norm_sub_rev, add_comm]
    exact add_le_add (w.shell g hg).le (dOut_dist g k)
  calc
    _ ≤ ∑ g ∈ w.S, (L ^ 6)⁻¹ * Real.exp (-(7/8) * dOut g k) := by
      refine Finset.sum_le_sum fun g _ => ?_
      refine le_trans (mul_le_mul_of_nonneg_right (ψ_le _ _ _ _) ENNReal.toReal_nonneg) ?_
      rw [jacobian_eq_exp, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      change -delta (kappa g) + delta (tOut g k) ≤ _
      have h := dOut_nonneg g k
      unfold dOut at *
      linarith
    _ ≤ C := by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (pow_pos w.L_pos _), mul_comm (L^6)]
      exact hP.output w.S w.mem k _ w.large hs

end Walk
end KLP.Shell
