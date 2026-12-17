import Problem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The elementary root subgroups of the actual special linear group in Problem.lean.
The order of the factors fixes the signs in the dual shear. -/
noncomputable section
open Matrix
namespace KLP.Spectral

variable {d : ℕ} {i j k l : Fin d}

/-- The root subgroup with matrix I + tEᵢⱼ. -/
abbrev root (hij : i ≠ j) (t : ℝ) : G d :=
  Matrix.SpecialLinearGroup.transvection hij t

theorem root_coe (hij : i ≠ j) (t : ℝ) :
    (root hij t).val = 1 + Matrix.single i j t := rfl

@[simp] theorem root_zero (hij : i ≠ j) : root hij 0 = 1 :=
  Matrix.SpecialLinearGroup.transvection_coeff_zero hij

theorem root_add (hij : i ≠ j) (s t : ℝ) : root hij (s+t) = root hij s * root hij t :=
  Matrix.SpecialLinearGroup.transvection_add hij s t

theorem root_inv (hij : i ≠ j) (s : ℝ) : (root hij s)⁻¹ = root hij (-s) :=
  Matrix.SpecialLinearGroup.transvection_inv hij s

theorem root_continuous (hij : i ≠ j) : Continuous (root hij) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t ↦ (root hij t).val)
  apply continuous_matrix
  intro a b
  simp only [root_coe, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> fun_prop

theorem root_comm (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i) (s t : ℝ) :
    root hij s * root hkl t = root hkl t * root hij s := by
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.coe_mul, root_coe, add_mul, mul_add, hjk, hli]
  abel

/-- A horizontal shear changes the second commuting direction. -/
theorem root_shear (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (s t : ℝ) :
    root hjl t * root hij s = root hij s * (root hil (-s*t) * root hjl t) := by
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.coe_mul, root_coe, add_mul, mul_add, hil.symm,
    hjl.symm, hij.symm, ← Matrix.single_neg]
  abel

/-- Diagonal scaling of an elementary root, using a division-free hypothesis. -/
theorem root_diagonal (hij : i ≠ j) (D : G d) (w : Fin d → ℝ)
    (hD : D.val = Matrix.diagonal w) {s t : ℝ} (h : s * w j = w i * t) :
    root hij s * D = D * root hij t := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, root_coe, hD, add_mul, mul_add, one_mul, mul_one]
  congr 1
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
  split_ifs with he
  · obtain ⟨rfl, rfl⟩ := he
    exact h
  simp

open Matrix.SpecialLinearGroup in
private theorem diag2n_expansion (hij : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    (diag2n hij a ha).val = 1 + Matrix.single i i (a-1) + Matrix.single j j (a⁻¹-1) := by
  ext k l
  by_cases h : k = l
  · subst l
    by_cases hi : k = i
    · subst k
      simp [diag2n_coe, hij.symm]
    by_cases hj : k = j
    · subst k
      simp [diag2n_coe, hij, hij.symm]
    simp [diag2n_coe, hi, hj, Ne.symm hi, Ne.symm hj]
  simp only [diag2n_coe, Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply,
    Matrix.single_apply]
  have hi : ¬(i = k ∧ i = l) := fun e ↦ h (e.1.symm.trans e.2)
  have hj : ¬(j = k ∧ j = l) := fun e ↦ h (e.1.symm.trans e.2)
  simp [h, hi, hj]

open Matrix.SpecialLinearGroup in
/-- A perturbation of a diagonal by a small opposite-root element factors as
two possibly large positive-root elements around a small opposite-root one. -/
theorem root_gauss (hij : i ≠ j) (a : ℝ) (ha : a ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    root hij ((a-1)/t) * root hij.symm t * root hij ((a⁻¹-1)/t) =
      diag2n hij a ha * root hij.symm (a*t) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, root_coe, diag2n_expansion, add_mul, mul_add,
    one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    add_zero]
  ext u v
  simp only [Matrix.add_apply, Matrix.single_apply]
  by_cases hu : i = u <;> by_cases hv : j = v
  · subst u; subst v
    simp [hij, hij.symm]
    field_simp
    ring
  · subst u
    by_cases hv' : i = v
    · subst v
      simp [hij.symm, div_mul_cancel₀ _ ht]
    simp [hv, hv', hij.symm]
  · subst v
    by_cases hu' : j = u
    · subst u
      simp [hij]
      field_simp
      ring
    simp [hu, hu']
  · simp [hu, hv]
    split <;> field_simp <;> ring

end KLP.Spectral
