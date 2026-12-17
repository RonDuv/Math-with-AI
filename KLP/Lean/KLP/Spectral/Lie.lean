import KLP.Spectral.Plane
import Mathlib.Tactic.FinCases

/-! Matrix coefficient and frequency bounds specialized to SL(d,ℝ). -/
noncomputable section
open MeasureTheory
open scoped ComplexInnerProductSpace

namespace KLP.Spectral.SLRep

variable {d : ℕ} {i j l : Fin d} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R : SLRep d H)

private theorem pair_ne (hil : i ≠ l) (hjl : j ≠ l) : ∀ k : Fin 2, ![i,j] k ≠ l := by
  intro k
  fin_cases k
  · exact hil
  exact hjl

private theorem pair_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

private theorem pair_cases' (k : Fin 2) : k = 1 ∨ k = 0 := (pair_cases k).symm

/-- The negative root is tested using Lipschitz estimates only in the positive direction. -/
theorem root_mixing (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (f g : H) (hf : R.Centered f) (hg : R.Centered g)
    {h L M s : ℝ} (hh : 0 < h) (hs : 2 ≤ |s| * h^3) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLf : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - R.act (root hij t) f‖ ≤ L*t)
    (hMg : ∀ t, 0 ≤ t → t ≤ 3*h → ‖g - R.act (root hij t) g‖ ≤ M*t) :
    ‖⟪R.act (root hij.symm s) f, g⟫‖ ≤ h * (‖f‖ + 3*L) * ‖g‖ + ‖f‖ * (h * (‖g‖ + 3*M)) := by
  let hI := pair_ne hil hjl
  exact (R.column hI).unipotent_mixing (measurable_coord 0) (measurable_coord 1)
    (R.column_shears hI 0 1 hij pair_cases) (R.column_shears hI 1 0 hij.symm pair_cases')
    f g (R.column_no_atom hI 0 1 hf) (R.column_no_atom hI 0 1 hg) hh hs hL hM hLf hMg

/-- At scale q⁸ the low root component costs at most a constant times q. -/
theorem root_low (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (f : H) (hf : R.Centered f)
    {q L τ : ℝ} (hq : 0 < q) (hτ : 0 ≤ τ) (hscale : 2*τ ≤ q^8) (hL : 0 ≤ L)
    (hlip : ∀ t, 0 ≤ t → t ≤ 3*q^2 → ‖f - R.act (root hij t) f‖ ≤ L*t) :
    ‖(R.rootAct hij.symm).proj (measurable_low τ) f‖ ≤ 4*q*(‖f‖ + 3*L) := by
  let hI := pair_ne hil hjl
  exact (R.rootAct hij.symm).norm_proj_low_of_shear (R.column hI)
    (measurable_coord 0) (measurable_coord 1) (R.column_shears hI 0 1 hij pair_cases)
    (R.column_shears hI 1 0 hij.symm pair_cases') f (R.column_no_atom hI 0 1 hf)
    hq hτ hscale hL hlip

theorem diagonal_mixing (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (D : G d) (w : Fin d → ℝ) (hD : D.val = Matrix.diagonal w) (hw : ∀ k, 0 < w k)
    (f g : H) (hf : R.Centered f) (hg : R.Centered g)
    {h L M : ℝ} (hh : 0 < h) (hratio : w j ≤ h^6 * w i) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLf : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - R.act (root hij t) f‖ ≤ L*t)
    (hMg : ∀ t, 0 ≤ t → t ≤ 3*h → ‖g - R.act (root hij.symm t) g‖ ≤ M*t) :
    ‖⟪R.act D f, g⟫‖ ≤ h * (‖f‖ + 3*L) * ‖g‖ + ‖f‖ * (h * (‖g‖ + 3*M)) := by
  let hI := pair_ne hil hjl
  obtain ⟨π,hπ,hi,hj,hπf⟩ := R.column_diagonal hI 0 1 zero_ne_one pair_cases D w hD
    (c := w l / w i) (e := w l / w j) (mul_div_cancel₀ _ (hw i).ne')
    (mul_div_cancel₀ _ (hw j).ne')
  have hr : w l / w i ≤ h^6 * (w l / w j) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (hw i) (hw j)]
    exact (mul_le_mul_of_nonneg_left hratio (hw l).le).trans (le_of_eq (by ring))
  exact (R.column hI).diagonal_mixing (measurable_coord 0) (measurable_coord 1)
    (R.column_shears hI 0 1 hij pair_cases) (R.column_shears hI 1 0 hij.symm pair_cases')
    (R.act D) hπ hπf (div_pos (hw l) (hw i)).le (div_pos (hw l) (hw j)).le hi hj
    f g (R.column_no_atom hI 0 1 hf) (R.column_no_atom hI 1 0 hg) hh hr hL hM hLf hMg

/-- Projection leakage for [Eᵢⱼ,Eⱼₗ] = Eᵢₗ. -/
theorem heisenberg (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (f : H)
    {A B h L : ℝ} (hA : 0 < A) (hB : 0 < B) (hh : 0 < h) (hscale : B ≤ A*h^3)
    (hL : 0 ≤ L) (hlip : ∀ t, 0 ≤ t → t ≤ 3*h → ‖f - R.act (root hij t) f‖ ≤ L*t) :
    ‖(R.rootAct hjl).proj (measurable_low B) f‖ ≤
      ‖(R.rootAct hil).proj (measurable_low A) f‖ + h*(‖f‖ + 3*L) :=
  R.column_heisenberg (pair_ne hil hjl) 0 1 hij f hA hB hh hscale hL hlip

end KLP.Spectral.SLRep
