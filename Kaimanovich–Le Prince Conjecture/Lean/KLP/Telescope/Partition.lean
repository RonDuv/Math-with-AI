import KLP.Telescope.Net

/-! Finite directional decomposition of the discrepancy. The same frequency
direction works for all the cells in each piece. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Prefix KLP.Moving
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope
variable {Γ : Subgroup (G 7)} {R L D δ : ℝ} {n p : ℕ}

theorem near_supported' (hp : 0 < p) (hD : 0 < D)
    (S : Finset (G 7)) (B : Cell) :
    Prefix.Supported S R (3*D*p) 0 1 B (near R D p B) := by
  intro g hg k
  have h := near_supported (R:=R) hp hD S B g hg k
  refine ⟨h.1,fun he => ⟨(h.2 he).1.trans ?_,(h.2 he).2⟩⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem scaled_coord (hR : 0 < R) (hp : 0 < p) {B : Cell} {t q : Weight 7}
    (h : ‖scaled R p B t - q‖ ≤ δ) (i : Dir) :
    |gaps t i - R * (B i : ℝ) - R*p*q i| ≤ δ*(R*p) := by
  have hc : |(scaled R p B t - q) i| ≤ δ := (norm_le_pi_norm _ i).trans h
  have he : gaps t i - R * (B i : ℝ) - R*p*q i = (scaled R p B t - q) i * (R*p) := by
    simp only [scaled,rate,label,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < R*p)]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

namespace Net
variable (N : Net D δ) (w : Walk Γ R L)

def localize (n p : ℕ) (q : Weight 7) (B : Cell) : Mask :=
  fun g => ⟨fun k => discrepancy w n p D B g k * N.coeff q (scaled R p B (tOut g k)),
    (discrepancy w n p D B g).continuous.mul ((N.continuous_coeff q).comp
      ((continuous_scaled R p B).comp (Walk.continuous_tOut g)))⟩

theorem localize_eval (q : Weight 7) (B : Cell) (g : G 7) (k : K) :
    N.localize w n p q B g k =
      discrepancy w n p D B g k * N.coeff q (scaled R p B (tOut g k)) := rfl

theorem localize_sum (hp : 2 ≤ p) (hD : 112 ≤ D) (B : Cell)
    {g : G 7} (hg : g ∈ w.products (n+1)) (k : K) :
    discrepancy w n p D B g k = ∑ q ∈ N.Q, N.localize w n p q B g k := by
  simp only [localize_eval, ← Finset.mul_sum]
  by_cases h : discrepancy w n p D B g k = 0
  · rw [h,zero_mul]
  rw [N.coeff_sum (discrepancy_support hg hp hD h),mul_one]

theorem direction {D₀ : ℝ} (hd : 4*D₀ ≤ D) {q : Weight 7} (hq : q ∈ N.Q) :
    ∃ i : Dir, 0 ≤ q i ∨ q i ≤ -D₀ := by
  obtain ⟨i,hi⟩ := max_index q
  refine ⟨i,?_⟩
  by_cases h : 0 ≤ q i
  · exact Or.inl h
  rw [abs_of_neg (not_le.mp h)] at hi
  exact Or.inr (by linarith [(N.within q hq).1])

theorem boundary (hR : 1 ≤ R) (hp : 2 ≤ p) (hD : 112 ≤ D)
    (J : Finset Cell) (q : Weight 7) (i : Dir) :
    Boundary w (n+1) p J (N.localize w n p q)
      (3*D) (12+4*N.lipCost) δ (q i) i := by
  refine ⟨?_,?_,?_⟩
  · intro B _ g hg k
    rw [localize_eval,abs_mul]
    have hc := N.coeff_unit q (scaled R p B (tOut g k))
    refine ⟨(mul_le_of_le_one_left (abs_nonneg _) (discrepancy_le hg _)).trans
      ((abs_of_nonneg hc.1).trans_le hc.2),fun h => ⟨?_,dOut_nonneg _ _⟩⟩
    apply (scaled_le (p:=p) (by omega) B (tOut g k)).mp
    exact (discrepancy_support hg hp hD (left_ne_zero_of_mul h)).2
  · intro B _ g _ k h
    rw [localize_eval] at h
    exact scaled_coord w.R_pos (by omega) (N.coeff_support (right_ne_zero_of_mul h)) i
  · intro B _ g hg k l d h
    rw [localize_eval,localize_eval,← sub_add_sub_cancel
      (discrepancy w n p D B g k * N.coeff q (scaled R p B (tOut g k)))
      (discrepancy w n p D B g l * N.coeff q (scaled R p B (tOut g k))),
      ← sub_mul,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hc := N.coeff_unit q (scaled R p B (tOut g k))
    have hs := (scaled_diff hR (p:=p) (by omega) B _ _).trans
      (mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ) ≤ 4))
    refine (add_le_add
      ((mul_le_of_le_one_right (abs_nonneg _) ((abs_of_nonneg hc.1).trans_le hc.2)).trans
        (discrepancy_lip hg hR hp (by linarith) B h))
      ((mul_le_of_le_one_left (abs_nonneg _) (discrepancy_le hg B)).trans
        ((N.coeff_lip q _ _).trans (mul_le_mul_of_nonneg_left hs N.lipCost_nonneg)))).trans_eq ?_
    ring

end Net
end KLP.Telescope
