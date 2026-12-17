import KLP.Products.Average

/-! Each group coefficient is a probability of a single product. -/
open KLP.Haar
open scoped Classical Pointwise
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L : ℝ} (w : Walk Γ R L)

theorem coeff_zero {n : ℕ} {g : G 7} (hg : g ∉ w.products n) : w.coeff n g = 0 := by
  cases n with
  | zero =>
    have hn : g ≠ 1 := by simpa using hg
    simp [coeff, hn]
  | succ n =>
    rw [products_succ] at hg
    rw [coeff]
    refine Finset.sum_eq_zero fun h hh => Finset.sum_eq_zero fun s hs => ?_
    exact ite_eq_right (fun he => hg (Finset.mem_mul.mpr ⟨h,hh,s,hs,he⟩))

theorem avg_eq_coeff (n : ℕ) (g : G 7) :
    w.avg n (fun h => if h = g then (1:ℝ) else 0) = w.coeff n g := by
  unfold avg
  by_cases hg : g ∈ w.products n
  · rw [Finset.sum_eq_single_of_mem g hg]
    · simp
    · intro x _ hne
      simp [hne]
  · rw [w.coeff_zero hg]
    exact Finset.sum_eq_zero fun x hx => by
      simp [show x ≠ g from fun he => hg (he ▸ hx)]

theorem coeff_inv (n : ℕ) (g : G 7) : w.coeff n g⁻¹ = w.coeff n g := by
  rw [← avg_eq_coeff, ← avg_eq_coeff, ← w.avg_inv n (fun h => if h = g⁻¹ then (1:ℝ) else 0)]
  simp

theorem coeff_step (n : ℕ) (g : G 7) : w.coeff (n+1) g =
    ∑ h ∈ w.products n, if h⁻¹*g ∈ w.S then w.coeff n h * w.p (h⁻¹*g) else 0 := by
  rw [coeff]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hs : h⁻¹*g ∈ w.S
  · rw [ite_eq_left hs, Finset.sum_eq_single_of_mem _ hs]
    · rw [ite_eq_left (mul_inv_cancel_left _ _)]
    · intro s _ hn
      exact ite_eq_right (fun he => hn (by rw [← he, inv_mul_cancel_left]))
  · rw [ite_eq_right hs]
    exact Finset.sum_eq_zero fun s hmem => ite_eq_right (fun he => hs (by
      rw [← he, inv_mul_cancel_left]
      exact hmem))

theorem coeff_le_one (n : ℕ) (g : G 7) : w.coeff n g ≤ 1 := by
  by_cases hg : g ∈ w.products n
  · exact (Finset.single_le_sum (f := w.coeff n) (fun h _ => w.coeff_nonneg n h) hg).trans_eq
      (w.coeff_sum n)
  · rw [w.coeff_zero hg]
    exact zero_le_one

end KLP.Shell.Walk
