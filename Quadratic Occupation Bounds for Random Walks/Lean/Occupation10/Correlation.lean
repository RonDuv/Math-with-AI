import Occupation10.Elementary

/-! Finite correlation kernels for the right regular action. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace Pointwise
noncomputable section
namespace Occupation10
variable {G : Type} [Group G]

def corr (f : G →₀ ℝ) (x : G) : ℝ := ⟪f, rho x f⟫_ℝ

theorem corr_eq (f : G →₀ ℝ) (x : G) :
    corr f x = ∑ i ∈ f.support, f i * f (i * x) := rfl

@[simp] theorem corr_one (f : G →₀ ℝ) : corr f 1 = ‖f‖^2 := by
  rw [corr, map_one]
  exact real_inner_self_eq_norm_sq _

theorem corr_nonneg {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) (g : G) : 0 ≤ corr f g :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hf (i*g))

theorem corr_disp (f : G →₀ ℝ) (x : G) :
    ‖rho x f - f‖^2 = 2 * (‖f‖^2 - corr f x) := by
  rw [norm_sub_rev, norm_sub_sq_real, LinearIsometryEquiv.norm_map, corr]
  ring

theorem corr_le (f : G →₀ ℝ) (x : G) : corr f x ≤ ‖f‖^2 := by
  linarith only [corr_disp f x, sq_nonneg ‖rho x f - f‖]

def diffs (f : G →₀ ℝ) : Finset G := f.support⁻¹ * f.support

theorem mem_diffs {f : G →₀ ℝ} {i j : G} (hi : i ∈ f.support) (hj : j ∈ f.support) :
    i⁻¹ * j ∈ diffs f := Finset.mul_mem_mul (Finset.inv_mem_inv hi) hj

theorem corr_supp {f : G →₀ ℝ} {g : G} (h : g ∉ diffs f) : corr f g = 0 := by
  rw [corr_eq]
  apply Finset.sum_eq_zero
  intro i hi
  have : f (i*g) = 0 := by
    by_contra hh
    exact h (by simpa only [inv_mul_cancel_left] using mem_diffs hi (Finsupp.mem_support_iff.mpr hh))
  rw [this, mul_zero]

theorem sum_corr {f : G →₀ ℝ} {T : Finset G} (hT : diffs f ⊆ T) :
    ∑ x ∈ T, corr f x = (total f)^2 := by
  simp only [corr_eq, total, sq]
  rw [Finset.sum_comm, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  symm
  apply Finset.sum_of_injOn (i⁻¹ * ·) (mul_right_injective _).injOn
  · exact fun _ hj => hT (mem_diffs hi hj)
  · intro x _ hx
    have : f (i*x) = 0 := by
      by_contra hy
      exact hx ⟨i*x, Finsupp.mem_support_iff.mpr hy, inv_mul_cancel_left _ _⟩
    rw [this, mul_zero]
  · intro j _
    rw [mul_inv_cancel_left]

theorem sum_corr_le {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) (T : Finset G) :
    ∑ x ∈ T, corr f x ≤ (total f)^2 := by
  rw [← sum_corr (f := f) (Finset.subset_union_left (s₂ := T))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun x _ _ => corr_nonneg hf x)

theorem energy_pos [Infinite G] {S : Finset G} (hS : Marks S)
    {f : G →₀ ℝ} (hne : f ≠ 0) : 0 < energy S f := by
  by_contra! h
  have hz := le_antisymm h (energy_nonneg _ _)
  obtain ⟨g,hg⟩ := Infinite.exists_notMem_finset (diffs f)
  obtain ⟨w, hw, rfl⟩ := hS.2.2 g
  have he := word_displacement f w hw
  rw [hz, mul_zero, Real.sqrt_zero, mul_zero] at he
  have hp := norm_pos_iff.mpr hne
  have hc := corr_disp f w.prod
  rw [corr_supp hg, le_antisymm he (norm_nonneg _)] at hc
  linarith only [hc, sq_pos_of_pos hp]

/-- The displacement ball, with its finite support made explicit. -/
def dball (f : G →₀ ℝ) (r : ℝ) : Finset G :=
  (diffs f).filter fun x => ‖rho x f - f‖ ≤ r

theorem mem_dball {f : G →₀ ℝ} {r : ℝ} (hr : r ≤ ‖f‖) (hf : f ≠ 0) {x : G} :
    x ∈ dball f r ↔ ‖rho x f - f‖ ≤ r := by
  refine (Finset.mem_filter).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra hx
  have hp := norm_pos_iff.mpr hf
  have hc := corr_disp f x
  rw [corr_supp hx] at hc
  have hsq : ‖rho x f - f‖^2 ≤ ‖f‖^2 := by gcongr; exact h.trans hr
  linarith only [hsq, hc, sq_pos_of_pos hp]

theorem dball_disp {f : G →₀ ℝ} {r : ℝ} {x : G} (hx : x ∈ dball f r) :
    ‖rho x f - f‖ ≤ r := (Finset.mem_filter.mp hx).2

theorem dball_card {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) {r : ℝ} (hr : r ≤ ‖f‖) :
    (↑(dball f r).card : ℝ) * ‖f‖^2 ≤ 2 * (total f)^2 := by
  calc
    _ = ∑ _x ∈ dball f r, ‖f‖^2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ dball f r, 2 * corr f x := by
      apply Finset.sum_le_sum
      intro x hx
      have hd : ‖rho x f - f‖^2 ≤ ‖f‖^2 := by gcongr; exact (dball_disp hx).trans hr
      linarith only [hd, corr_disp f x]
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact sum_corr_le hf _
end Occupation10
