import KLP.Moving.Entry

/-! A regular triangular time has a unique largest exponent on the
nonzero entries of the conjugated root. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Spectral KLP.Prefix
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {i : Fin 7} (hi : i ≠ 0) {B b ρ : ℝ} {u : positive 7} {t : Weight 7}

theorem lesser_gap (ht : Regular t ρ) (hρ : 0 ≤ ρ) {j l : Fin 7} (hj : j ≤ i)
    (hne : ¬(j = i ∧ l = 0)) :
    height t l - height t j ≤ height t 0 - height t i - ρ := by
  have h0 : (0 : Fin 7) ≤ l := Fin.zero_le _
  rcases hj.eq_or_lt with h|h
  · subst j
    have hl := h0.lt_of_ne (fun he => hne ⟨rfl, he.symm⟩)
    linarith [ht _ _ hl]
  · have h' := ht _ _ h
    rcases h0.eq_or_lt with e|e
    · subst l
      linarith
    · linarith [ht _ _ e]

theorem other_entry (hu : size u.val ≤ B) (hu' : size u.val⁻¹ ≤ B)
    (t : Weight 7) (w : ℝ) (j l : Fin 7) :
    |((adjust u t)⁻¹ * root hi w * adjust u t) j l - (1 : G 7) j l| ≤
      B^2 * |w| * Real.exp (height t l - height t j) := by
  rw [adj_entry, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [mul_right_comm, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    ((Kernel.entry_le _ _ _).trans hu) ((Kernel.entry_le _ _ _).trans hu') (abs_nonneg _)
    ((size_nonneg _).trans hu)) (abs_nonneg _)

def leading (hi : i ≠ 0) (u : positive 7) (t : Weight 7) (w : ℝ) :=
  root hi (w * Real.exp (height t 0 - height t i + Sampling.logRatio i (weight u)))


theorem off (ht : Regular t ρ) (hρ : 0 ≤ ρ)
    (hu : size u.val ≤ B) (hu' : size u.val⁻¹ ≤ B) (w : ℝ) :
    ‖flat ((adjust u t)⁻¹ * root hi w * adjust u t) - flat (leading hi u t w)‖
      ≤ B^2 * |w| * Real.exp (height t 0 - height t i - ρ) := by
  refine (flat_sub_le_iff (by positivity)).mpr fun j l => ?_
  have he : leading hi u t w j l - (1 : G 7) j l =
      Matrix.single i 0 (w * Real.exp (height t 0 - height t i +
        Sampling.logRatio i (weight u))) j l := by
    change (leading hi u t w).val j l - (1 : Matrix (Fin 7) (Fin 7) ℝ) j l = _
    rw [leading, root_coe, Matrix.add_apply, add_sub_cancel_left]
  rw [← sub_sub_sub_cancel_right _ _ ((1 : G 7) j l), he, Matrix.single_apply]
  by_cases h : i = j ∧ 0 = l
  · rw [ite_eq_left h, h.1.symm, h.2.symm, leading_entry, sub_self, abs_zero]
    positivity
  rw [ite_eq_right h, sub_zero]
  rcases le_or_gt j i with hj|hj
  · exact (other_entry hi hu hu' t w j l).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (lesser_gap ht hρ hj (fun H => h ⟨H.1.symm,H.2.symm⟩))) (by positivity))
  · rw [adj_entry, (mem_parabolic _).mp u.property.1 _ _ hj, zero_mul, zero_mul, zero_mul, abs_zero]
    positivity

theorem inc_leading (hu : size u.val ≤ B) (hu' : size u.val⁻¹ ≤ B) (w : ℝ) :
    inc (leading hi u t w) ≤ B^2 * |w| * Real.exp (height t 0 - height t i) := by
  rw [leading, inc_root, ← leading_entry hi u]
  exact other_entry hi hu hu' t w i 0

theorem inc_adjust (ht : Regular t ρ) (hρ : 0 ≤ ρ)
    (hu : size u.val ≤ B) (hu' : size u.val⁻¹ ≤ B) (w : ℝ) :
    inc ((adjust u t)⁻¹ * root hi w * adjust u t)
      ≤ 2 * (B^2 * |w| * Real.exp (height t 0 - height t i)) := by
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flat (leading hi u t w)) _).trans
    (add_le_add ((off hi ht hρ hu hu' w).trans ?_) (inc_leading hi hu hu' w))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ hρ)) (by positivity)

end KLP.Moving
