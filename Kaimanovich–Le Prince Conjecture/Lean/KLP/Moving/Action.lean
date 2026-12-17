import KLP.Moving.Scale

/-! Exact and leading-order motions of the terminal point. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling KLP.Spectral
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {i : Fin 7} (hi : i ≠ 0)

def stepRoot (Q s : ℝ) := root hi (s / Real.exp Q)

def band (i : Fin 7) (t : Weight 7) (u : positive 7) (Q : ℝ) :=
  Q - (height t 0 - height t i) - logRatio i (weight u)

def change (g x : G 7) (p : positive 7) :=
  upper g (kPart x) * pPart (endPoint g x p)

def exactMove (p : positive 7) (Q s : ℝ) :=
  p.val⁻¹ * stepRoot hi Q s * p.val

def mainMove (g x : G 7) (p : positive 7) (Q s : ℝ) :=
  (change g x p).val⁻¹ *
    stepRoot hi (band i (tOut g (kPart x)) (pPart x) Q) s * (change g x p).val

theorem stepRoot_inv (Q s : ℝ) : (stepRoot hi Q s)⁻¹ = stepRoot hi Q (-s) := by
  rw [stepRoot, stepRoot, root_inv, neg_div]

theorem main_step (u : positive 7) (t : Weight 7) (Q s : ℝ) :
    stepRoot hi (band i t u Q) s = leading hi u t (s / Real.exp Q) := by
  rw [stepRoot, leading, band, sub_sub, Real.exp_sub]
  congr 1
  field_simp

theorem move_factor (g x : G 7) (p : positive 7) (Q s : ℝ) :
    exactMove hi p Q s =
    (change g x p).val⁻¹ *
      ((adjust (pPart x) (tOut g (kPart x)))⁻¹ * stepRoot hi Q s *
        adjust (pPart x) (tOut g (kPart x))) * (change g x p).val := by
  rw [exactMove, increment_factor g x p, mul_inv_rev]
  simp only [change, mul_assoc]

theorem main_end (g x : G 7) (p : positive 7) (Q s : ℝ) :
    endPoint g x p * mainMove hi g x p Q s =
    (act g⁻¹ (kPart x)).val * (upper g (kPart x)).val⁻¹ *
      (stepRoot hi (band i (tOut g (kPart x)) (pPart x) Q) s * (change g x p).val) := by
  have he : endPoint g x p * (change g x p).val⁻¹ =
      (act g⁻¹ (kPart x)).val * (upper g (kPart x)).val⁻¹ := by
    rw [change, Subgroup.coe_mul, mul_inv_rev, ← mul_assoc, ← end_k g x p]
    conv_lhs => lhs; lhs; rw [← factor (endPoint g x p)]
    rw [mul_inv_cancel_right]
  rw [mainMove, ← mul_assoc, ← mul_assoc, he, mul_assoc]


structure Valid (i : Fin 7) (g x : G 7) (p : positive 7) (b ρ Q : ℝ) : Prop where
  source : pPart x ∈ pRegion b
  target : pPart (endPoint g x p) ∈ pRegion b
  defect : dOut g (kPart x) ≤ b
  regular : Regular (tOut g (kPart x)) ρ
  gap : height (tOut g (kPart x)) 0 - height (tOut g (kPart x)) i + 200*b ≤ Q

variable {g x : G 7} {p : positive 7} {b ρ Q : ℝ}

theorem Valid.change_size (h : Valid i g x p b ρ Q) (hb : Large b) :
    size (change g x p).val ≤ Real.exp (8*b) ∧ size (change g x p).val⁻¹ ≤ Real.exp (8*b) :=
  pRegion_size (hb.upper_region h.defect h.target)

theorem Valid.clock (h : Valid i g x p b ρ Q) (hb : Large b) {s : ℝ}
    (hs : |s| ≤ Real.exp b) :
    (Real.exp b)^2 * |s / Real.exp Q| *
      Real.exp (height (tOut g (kPart x)) 0 - height (tOut g (kPart x)) i)
      ≤ Real.exp (-197*b) := by
  rw [abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  refine (exp_product (exp_product (by rw [← Real.exp_nat_mul] : Real.exp b ^ 2 ≤
    Real.exp ((2:ℕ)*b)) (exp_product hs le_rfl (Real.exp_pos _).le) (by positivity))
    le_rfl (Real.exp_pos _).le).trans ?_
  apply Real.exp_le_exp.mpr
  push_cast
  linarith [h.gap]

end KLP.Moving
