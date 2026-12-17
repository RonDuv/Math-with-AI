import KLP.Moving.Action

/-! Uniform displacement estimates in the shifted source kernel. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling KLP.Spectral
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {i : Fin 7} (hi : i ≠ 0) {g x : G 7} {p : positive 7} {b ρ Q s : ℝ}

theorem conjugated {v z : G 7} {a : ℝ} (hb : Large b)
    (hv : size v ≤ Real.exp (8*b)) (hv' : size v⁻¹ ≤ Real.exp (8*b))
    (hz : inc z ≤ Real.exp a) :
    inc (v⁻¹ * z * v) ≤ Real.exp (18*b+a) := by
  have hn := size_nonneg v
  refine (inc_conj _ _).trans ?_
  refine (exp_product (exp_product (exp_product hb.fortyNine hv' (size_nonneg _))
    hv hn) hz (inc_nonneg z)).trans_eq ?_
  congr 1
  ring

namespace Valid
variable (h : Valid i g x p b ρ Q) (hb : Large b) (hρ : 0 ≤ ρ) (hs : |s| ≤ Real.exp b)
include h hb hρ hs

theorem source_inc : inc (stepRoot hi Q s) ≤ Real.exp (-199*b) := by
  have hgap := h.regular 0 i (Fin.pos_of_ne_zero hi)
  rw [stepRoot, inc_root, abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  exact (exp_product hs le_rfl (Real.exp_pos _).le).trans
    (Real.exp_le_exp.mpr (by linarith [h.gap]))

theorem exact_inc : inc (exactMove hi p Q s) ≤ Real.exp (-178*b) := by
  obtain ⟨hu,hu'⟩ := pRegion_size h.source
  obtain ⟨hv,hv'⟩ := h.change_size hb
  rw [move_factor hi g x p Q s]
  refine (conjugated (a := -196*b) hb hv hv' ?_).trans_eq (by congr 1; ring)
  refine (inc_adjust hi h.regular hρ hu hu' _).trans ?_
  exact (exp_product hb.two (h.clock hb hs) (by positivity)).trans_eq (by congr 1; ring)

theorem main_error :
    inc ((mainMove hi g x p Q s)⁻¹ * exactMove hi p Q s) ≤ Real.exp (-ρ) := by
  obtain ⟨hu,hu'⟩ := pRegion_size h.source
  obtain ⟨hv,hv'⟩ := h.change_size hb
  let t := tOut g (kPart x)
  let u := pPart x
  let Y := leading hi u t (s / Real.exp Q)
  let Z := (adjust u t)⁻¹ * stepRoot hi Q s * adjust u t
  have hy : size Y⁻¹ ≤ Real.exp b := by
    have hh : inc Y⁻¹ ≤ Real.exp (-197*b) := by
      rw [show Y⁻¹ = leading hi u t (-(s / Real.exp Q)) by
        simp only [Y, leading, root_inv, neg_mul]]
      refine (inc_leading hi hu hu' _).trans ?_
      rw [abs_neg]
      exact h.clock hb hs
    refine (size_le_inc _).trans ((add_le_add_left
      (hh.trans (Real.exp_le_one_iff.mpr (by linarith [hb.pos]))) 1).trans ?_)
    linarith [hb.two]


  have he : ‖flat Z - flat Y‖ ≤ Real.exp (-197*b + -ρ) := by
    refine (off hi h.regular hρ hu hu' (s / Real.exp Q)).trans ?_
    rw [sub_eq_add_neg _ ρ, Real.exp_add _ (-ρ), ← mul_assoc]
    exact exp_product (h.clock hb hs) le_rfl (Real.exp_pos _).le
  have hz : inc (Y⁻¹*Z) ≤ Real.exp (b+b+(-197*b + -ρ)) :=
    (inc_inv_mul _ _).trans (exp_product (exp_product hb.seven hy (size_nonneg _))
      he (norm_nonneg _))
  have heq : (mainMove hi g x p Q s)⁻¹ * exactMove hi p Q s =
      (change g x p).val⁻¹ * (Y⁻¹ * Z) * (change g x p).val := by
    rw [move_factor hi g x p Q s, mainMove, main_step]
    simp only [Y, Z, t, u, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  rw [heq]
  exact (conjugated hb hv hv' hz).trans (Real.exp_le_exp.mpr (by linarith [hb.pos]))

end Valid
end KLP.Moving
