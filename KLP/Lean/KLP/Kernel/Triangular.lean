import KLP.Kernel.Profile
import KLP.Kernel.Major
import KLP.Spectral.Root

/-! Positive root contraction on the support of a defect bin. -/

open KLP.Haar KLP.Shell KLP.Exterior KLP.Spectral
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {i j : Fin 7} {R L B : ℝ}

theorem inc_root (hij : i ≠ j) (s : ℝ) : inc (root hij s) = |s| := by
  have he (a b : Fin 7) :
      root hij s a b - (1 : G 7) a b = Matrix.single i j s a b := by
    change (root hij s).val a b - (1 : Matrix (Fin 7) (Fin 7) ℝ) a b = _
    rw [root_coe, Matrix.add_apply, add_sub_cancel_left]
  apply le_antisymm
  · refine (inc_le_iff (abs_nonneg _)).mpr fun a b => ?_
    rw [he, Matrix.single_apply]
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  have h := entry_inc (root hij s) i j
  rwa [he, Matrix.single_apply_same] at h

theorem inc_conj (g h : G 7) :
    inc (g⁻¹ * h * g) ≤ 49 * size g⁻¹ * size g * inc h := by
  have hm := inc_inv_mul g (h * g)
  rw [← mul_assoc] at hm
  refine hm.trans ((mul_le_mul_of_nonneg_left (left_move h g)
    (mul_nonneg (by norm_num) (size_nonneg _))).trans_eq ?_)
  ring

theorem invSize_le (hB : 1 ≤ B) {g : G 7} (hg : size g ≤ B) :
    size g⁻¹ ≤ profileRate B * inc g + 1 := by
  have h0 := profileRate_nonneg (zero_le_one.trans hB)
  have h1 := inc_nonneg g
  refine (size_le_iff (by positivity)).mpr fun i j => ?_
  refine (gauge.entry _ _ _).trans ?_
  rw [kappa_inv]
  linarith [exp_kappa_upper hB hg (0 : Index).rev]

theorem coordinate_le (p : positive 7) (r : Root 7) :
    |nAfter p r| ≤ Real.exp (defect p) := by
  have ht := row_lower (weight p) (nAfter p) (rootIdx r)
  rw [a_nAfter, Pi.add_apply] at ht
  have hx : kappa p.val (rootIdx r) - weight p (rootIdx r) ≤ defect p :=
    (le_abs_self _).trans ((norm_le_pi_norm (kappa p.val - weight p) (rootIdx r)).trans
      (dist_le_defect p))
  refine (abs_entry_lower _ _).trans (Real.exp_le_exp.mpr ?_)
  rw [sigma_one]
  exact (le_sub_iff_add_le.mpr ht).trans hx

theorem inc_unipotent (v : NCoords 7) : inc (unipotent v).val ≤ ‖v‖ := by
  refine (inc_le_iff (norm_nonneg _)).mpr fun i j => ?_
  change |(1 + strict v) i j - (1 : Matrix (Fin 7) (Fin 7) ℝ) i j| ≤ _
  rw [Matrix.add_apply, add_sub_cancel_left, strict_apply]
  split
  · exact norm_le_pi_norm _ _
  · rw [abs_zero]
    exact norm_nonneg _

theorem nAfter_le (p : positive 7) : ‖nAfter p‖ ≤ Real.exp (defect p) :=
  (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun r => coordinate_le p r

theorem size_nAfter (p : positive 7) :
    size (unipotent (nAfter p)).val ≤ Real.exp (defect p) := by
  refine (size_le_iff (Real.exp_pos _).le).mpr fun i j => ?_
  rcases lt_trichotomy i j with h|h|h
  · exact (congrArg abs (congrFun (entries_unipotent (nAfter p)) ⟨(i,j),h⟩)).trans_le
      (coordinate_le p _)
  · subst j
    rw [unipotent_diag, abs_one]
    exact Real.one_le_exp_iff.mpr (defect_nonneg p)
  rw [(mem_parabolic _).mp (unipotent (nAfter p)).property.1 _ _ h, abs_zero]
  exact (Real.exp_pos _).le

def invFactor : ℝ := profileRate 1 + 1

theorem invFactor_one : 1 ≤ invFactor :=
  le_add_of_nonneg_left (profileRate_nonneg zero_le_one)

theorem invFactor_pos : 0 < invFactor := zero_lt_one.trans_le invFactor_one

theorem size_inv_nAfter (p : positive 7) :
    size (unipotent (nAfter p)).val⁻¹ ≤ invFactor * Real.exp (6 * defect p) := by
  have h1 := Real.one_le_exp_iff.mpr (defect_nonneg p)
  have hh := (inc_unipotent (nAfter p)).trans (nAfter_le p)
  refine (invSize_le h1 (size_nAfter p)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hh
      (profileRate_nonneg (Real.exp_pos _).le)) le_rfl).trans ?_)
  rw [invFactor, add_mul, one_mul]
  refine add_le_add (le_of_eq ?_) (Real.one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (defect_nonneg p)))
  have he : Real.exp (6 * defect p) = Real.exp (defect p) ^ 6 := by
    simpa using Real.exp_nat_mul (defect p) 6
  rw [he, profileRate, profileRate]
  ring

theorem regular_increment (hR : 0 ≤ R) {p : positive 7}
    (hp : ‖kappa p.val - center R‖ ≤ L + B) :
    Regular (weight p) (R - 4 * (L + defect p + B)) := by
  intro i j hij
  exact le_trans (by linarith [weight_near hp])
    ((regular_center hR).near (weight p) i j hij)

theorem root_move_a (hij : i ≠ j) (t : Weight 7) (s : ℝ) :
    root hij s * (a t).val = (a t).val *
      root hij (s * Real.exp (height t j - height t i)) := by
  apply root_diagonal hij _ _ (a_val t)
  rw [mul_left_comm (Real.exp _), ← Real.exp_add, add_sub_cancel]

theorem root_move_p (hij : i ≠ j) (p : positive 7) (s : ℝ) :
    inc (p.val⁻¹ * root hij s * p.val) ≤
      49 * invFactor * Real.exp (7 * defect p + height (weight p) j - height (weight p) i) *
      |s| := by
  let g := (unipotent (nAfter p)).val
  let t := weight p
  have he : p.val = (a t).val * g := congrArg Subtype.val (a_nAfter p).symm
  have hp : p.val⁻¹ * root hij s * p.val =
      g⁻¹ * root hij (s * Real.exp (height t j - height t i)) * g := by
    rw [he, mul_inv_rev, mul_assoc, ← mul_assoc (root hij s), root_move_a]
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [hp]
  refine (inc_conj _ _).trans ?_
  rw [inc_root, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hg := size_inv_nAfter p
  have hg' := size_nAfter p
  calc
    _ ≤ 49 * (invFactor * Real.exp (6 * defect p)) * Real.exp (defect p) *
      (|s| * Real.exp (height t j - height t i)) := by
        have := size_nonneg g
        have := invFactor_pos
        gcongr
    _ = _ := by
      rw [show 7 * defect p + height (weight p) j - height (weight p) i =
        6 * defect p + defect p + (height t j - height t i) by dsimp [t]; ring,
        Real.exp_add, Real.exp_add]
      ring

theorem root_move_shell (hR : 0 ≤ R) {p : positive 7}
    (hp : ‖kappa p.val - center R‖ ≤ L + B) (hij : i < j) (s : ℝ) :
    inc (p.val⁻¹ * root hij.ne s * p.val) ≤
      49 * invFactor * Real.exp (-R + 4 * (L + B) + 11 * defect p) * |s| := by
  refine (root_move_p hij.ne p s).trans ?_
  have := invFactor_pos
  have hh := regular_increment hR hp i j hij
  gcongr
  linarith

end KLP.Kernel
