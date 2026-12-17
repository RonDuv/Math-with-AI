import KLP.Exterior.Length

/-! Sine distance on real projective space in coordinates. We retain both
ordered copies of each two-by-two minor, so the scale factor is √2. -/
open Matrix
noncomputable section
namespace KLP.Exterior

variable {ι : Type} [Fintype ι]

def tensor (x y : ι → ℝ) : ι × ι → ℝ := fun ij => x ij.1 * y ij.2

def wedge (x y : ι → ℝ) : ι × ι → ℝ := tensor x y - tensor y x

omit [Fintype ι] in
theorem wedge_apply (x y : ι → ℝ) (i j : ι) :
    wedge x y (i,j) = x i * y j - y i * x j := rfl

def distLine (x y : ι → ℝ) : ℝ := len (wedge x y)

theorem dot_tensor (x y u v : ι → ℝ) :
    tensor x y ⬝ᵥ tensor u v = (x ⬝ᵥ u) * (y ⬝ᵥ v) := by
  simp only [dotProduct, Fintype.sum_prod_type, tensor]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem len_sub_sq (x y : ι → ℝ) :
    len (x-y)^2 = len x^2 + len y^2 - 2*(x ⬝ᵥ y) := by
  rw [len_dot,len_dot,len_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x]
  ring

theorem len_add_sq (x y : ι → ℝ) :
    len (x+y)^2 = len x^2 + len y^2 + 2*(x ⬝ᵥ y) := by
  rw [len_dot,len_dot,len_dot,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x]
  ring

theorem distLine_sq (x y : ι → ℝ) :
    distLine x y ^ 2 = 2 * (len x ^ 2 * len y ^ 2 - (x ⬝ᵥ y)^2) := by
  rw [distLine, wedge, len_sub_sq]
  simp only [len_dot,dot_tensor,dotProduct_comm y x]
  ring

theorem distLine_nonneg (x y : ι → ℝ) : 0 ≤ distLine x y := len_nonneg _

theorem distLine_orthogonal [DecidableEq ι] {A : Matrix ι ι ℝ} (ha : Aᵀ * A = 1)
    (x y : ι → ℝ) : distLine (A *ᵥ x) (A *ᵥ y) = distLine x y := by
  rw [← sq_eq_sq₀ (distLine_nonneg _ _) (distLine_nonneg _ _),distLine_sq,distLine_sq,
    len_orthogonal ha,len_orthogonal ha,dot_orthogonal ha]

theorem distLine_smul (a b : ℝ) (x y : ι → ℝ) :
    distLine (a • x) (b • y) = |a*b| * distLine x y := by
  have h : wedge (a • x) (b • y) = (a*b) • wedge x y := by
    funext ⟨i,j⟩
    simp only [wedge_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [distLine, h, len_smul, distLine]

theorem distLine_eq {x y : ι → ℝ} (hx : len x = 1) (hy : len y = 1) :
    distLine x y = len (tensor x x - tensor y y) := by
  rw [← sq_eq_sq₀ (distLine_nonneg _ _) (len_nonneg _),distLine_sq,len_sub_sq]
  rw [len_dot (tensor x x),len_dot (tensor y y),dot_tensor,dot_tensor,dot_tensor,
    ← len_dot x,← len_dot y,hx,hy]
  ring

theorem distLine_triangle {x y z : ι → ℝ} (hx : len x = 1) (hy : len y = 1) (hz : len z = 1) :
    distLine x z ≤ distLine x y + distLine y z := by
  rw [distLine_eq hx hz, distLine_eq hx hy, distLine_eq hy hz]
  simpa only [sub_add_sub_cancel] using
    len_add_le (tensor x x - tensor y y) (tensor y y - tensor z z)

theorem distLine_symm (x y : ι → ℝ) : distLine x y = distLine y x := by
  rw [← sq_eq_sq₀ (distLine_nonneg _ _) (distLine_nonneg _ _),distLine_sq,distLine_sq,
    dotProduct_comm y x,mul_comm (len y ^ 2)]

theorem distLine_self (x : ι → ℝ) : distLine x x = 0 := by
  rw [← sq_eq_sq₀ (distLine_nonneg _ _) le_rfl,distLine_sq,len_dot]
  ring

theorem distLine_le_two {x y : ι → ℝ} (hx : len x = 1) (hy : len y = 1) :
    distLine x y ≤ 2 := by
  rw [← sq_le_sq₀ (distLine_nonneg _ _) (by norm_num : (0:ℝ) ≤ 2),distLine_sq,hx,hy]
  nlinarith [sq_nonneg (x ⬝ᵥ y)]

theorem distLine_dichotomy {x y : ι → ℝ} (hx : len x = 1) (hy : len y = 1) :
    len (x-y) ≤ distLine x y ∨ len (x+y) ≤ distLine x y := by
  rcases le_total 0 (x ⬝ᵥ y) with h|h
  · left
    have ha := sq_nonneg (len (x-y))
    rw [len_sub_sq,hx,hy] at ha
    rw [← sq_le_sq₀ (len_nonneg _) (distLine_nonneg _ _),distLine_sq,len_sub_sq,hx,hy]
    nlinarith [mul_nonneg h ha]
  · right
    have ha := sq_nonneg (len (x+y))
    rw [len_add_sq,hx,hy] at ha
    rw [← sq_le_sq₀ (len_nonneg _) (distLine_nonneg _ _),distLine_sq,len_add_sq,hx,hy]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h ha]

theorem continuous_distLine : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => distLine p.1 p.2) := by
  apply continuous_len.comp
  apply continuous_pi
  rintro ⟨i,j⟩
  simp only [wedge_apply]
  fun_prop

theorem distLine_diagonal [DecidableEq ι] (w x y : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hw : ∀ i j, i ≠ j → |w i * w j| ≤ C) :
    distLine (Matrix.diagonal w *ᵥ x) (Matrix.diagonal w *ᵥ y) ≤ C * distLine x y := by
  rw [← sq_le_sq₀ (distLine_nonneg _ _) (mul_nonneg hc (distLine_nonneg _ _)),mul_pow,
    distLine,distLine,len_sq,len_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ _
  simp only [wedge_apply,Matrix.mulVec_diagonal]
  by_cases h : i = j
  · subst j
    rw [mul_comm (w i * y i), sub_self, mul_comm (y i), sub_self]
    simp
  · have he : w i * x i * (w j * y j) - w i * y i * (w j * x j) =
        w i * w j * (x i * y j - y i * x j) := by ring
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw i j h) _) (sq_nonneg _)

theorem abs_sub_len_mulVec_le (A : Matrix ι ι ℝ) {C : ℝ} (hc : 0 ≤ C)
    (ha : ∀ x, len (A *ᵥ x) ≤ C * len x) {x y : ι → ℝ} (hx : len x = 1) (hy : len y = 1) :
    |len (A *ᵥ x) - len (A *ᵥ y)| ≤ C * distLine x y := by
  rcases distLine_dichotomy hx hy with h|h
  · have ht := abs_sub_len_le (A *ᵥ x) (A *ᵥ y)
    rw [← Matrix.mulVec_sub] at ht
    exact ht.trans ((ha _).trans (mul_le_mul_of_nonneg_left h hc))
  · have ht := abs_sub_len_le (A *ᵥ x) (-(A *ᵥ y))
    have hn (v : ι → ℝ) : len (-v) = len v := by
      simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using len_smul (-1) v
    rw [hn, sub_neg_eq_add,← Matrix.mulVec_add] at ht
    exact ht.trans ((ha _).trans (mul_le_mul_of_nonneg_left h hc))

end KLP.Exterior
