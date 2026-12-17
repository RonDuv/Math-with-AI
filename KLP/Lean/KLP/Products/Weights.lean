import KLP.Shell.Data

/-! Convolution with collisions recorded by a single coefficient for
each product in the semigroup. -/
open KLP.Haar
open scoped Classical Pointwise
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L : ℝ} (w : Walk Γ R L)

/-- The exact finite product set. -/
def products (n : ℕ) : Finset (G 7) := w.S ^ n

@[simp] theorem products_zero : w.products 0 = {1} := by rw [products, pow_zero]; rfl
@[simp] theorem products_one : w.products 1 = w.S := by rw [products, pow_one]

theorem products_add (m n : ℕ) : w.products (m+n) = w.products m * w.products n :=
  pow_add w.S _ _

theorem products_succ (n : ℕ) : w.products (n+1) = w.products n * w.S := pow_succ _ _

theorem products_succ' (n : ℕ) : w.products (n+1) = w.S * w.products n := pow_succ' _ _

theorem product_mem (n : ℕ) (g : G 7) (hg : g ∈ w.products n) : g ∈ Γ := by
  induction n generalizing g with
  | zero =>
    rw [show g = 1 by simpa using hg]
    exact Γ.one_mem
  | succ n ih =>
    rw [products_succ] at hg
    obtain ⟨h,hh,s,hs,rfl⟩ := Finset.mem_mul.mp hg
    exact Γ.mul_mem (ih h hh) (w.mem _ hs)

theorem product_inv (n : ℕ) (g : G 7) (hg : g ∈ w.products n) : g⁻¹ ∈ w.products n := by
  induction n generalizing g with
  | zero =>
    have he : g = 1 := by simpa using hg
    simp [he]
  | succ n ih =>
    rw [products_succ] at hg
    obtain ⟨h,hh,s,hs,rfl⟩ := Finset.mem_mul.mp hg
    rw [mul_inv_rev, products_succ']
    exact Finset.mem_mul.mpr ⟨_,(w.mem_inv _).mpr hs,_,ih _ hh,rfl⟩

def coeff : ℕ → G 7 → ℝ
  | 0, g => if g = 1 then 1 else 0
  | n+1, g =>
    ∑ h ∈ w.products n, ∑ s ∈ w.S, if h*s = g then coeff n h * w.p s else 0

theorem coeff_nonneg (n : ℕ) (g : G 7) : 0 ≤ w.coeff n g := by
  induction n generalizing g with
  | zero => rw [coeff]; split <;> simp
  | succ n ih =>
    rw [coeff]
    refine Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun s _ => ?_
    split
    · exact mul_nonneg (ih _) (w.p_nonneg _)
    · exact le_rfl

theorem coeff_pos (n : ℕ) {g : G 7} (hg : g ∈ w.products n) : 0 < w.coeff n g := by
  induction n generalizing g with
  | zero => simp [coeff, show g = 1 by simpa using hg]
  | succ n ih =>
    rw [products_succ] at hg
    obtain ⟨h,hh,s,hs,rfl⟩ := Finset.mem_mul.mp hg
    rw [coeff]
    refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => ?_) ⟨h,hh,
      Finset.sum_pos' (fun y _ => ?_) ⟨s,hs,?_⟩⟩
    · split
      · exact mul_nonneg (w.coeff_nonneg _ _) (w.p_nonneg _)
      · exact le_rfl
    · split
      · exact mul_nonneg (w.coeff_nonneg _ _) (w.p_nonneg _)
      · exact le_rfl
    · rw [ite_eq_left rfl]
      exact mul_pos (ih hh) (w.p_pos hs)

end KLP.Shell.Walk
