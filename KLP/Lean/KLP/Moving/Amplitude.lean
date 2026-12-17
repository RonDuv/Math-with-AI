import KLP.Moving.Fixed
import KLP.Kernel.Mask

/-! Comparison of the scalar factors at a fixed triangular increment. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {Γ : Subgroup (G 7)} {R L : ℝ} {w : Walk Γ R L}

def tube (R r : ℝ) (B : Cell) (g : G 7) (k : K) : ℝ :=
  Kernel.mask (r+1) ‖rate R (tOut g k) - label B‖

theorem continuous_tube (R r : ℝ) (B : Cell) (g : G 7) :
    Continuous (tube R r B g) :=
  (continuous_mask _).comp (((continuous_const (y := R⁻¹)).smul
    (continuous_gaps.comp (Walk.continuous_tOut g))).sub (continuous_const (y := label B))).norm

theorem tube_on {r : ℝ} {B : Cell} {k l : K} {g : G 7} {b : ℝ}
    (hb : Large b) (hR : 1 ≤ R) (hk : admits R r 0 B k g)
    (hl : Close w g k l (Real.exp (-110*b))) : tube R r B g l = 1 := by
  refine mask_one ((norm_sub_le_norm_sub_add_norm_sub _ (rate R (tOut g k)) _).trans ?_)
  have h₁ := (rate_diff (zero_lt_one.trans_le hR) (tOut g l) (tOut g k)).trans
    (mul_le_mul_of_nonneg_left hl.symm.1 (by positivity))
  have h₂ : 4/R ≤ Real.exp b := by
    exact (div_le_self (by norm_num) hR).trans (by linarith [hb.seven])
  have h₃ := (exp_product h₂ le_rfl (Real.exp_pos (-110*b)).le).trans
    (Real.exp_le_one_iff.mpr (by linarith [hb.pos]))
  exact (add_le_add (h₁.trans h₃) hk.1).trans_eq (add_comm _ _)

structure Ready (w : Walk Γ R L) (i : Fin 7) (B : Cell) (g : G 7)
    (m : C(K, ℝ)) (r b ρ Q : ℝ) : Prop where
  abs : ∀ k, |m k| ≤ 1
  lip : ∀ k l, Close w g k l (Real.exp (-110*b)) →
    |m k - m l| ≤ Real.exp b * Real.exp (-110*b)
  cell : ∀ k, m k ≠ 0 → admits R r 0 B k g
  defect : ∀ k, m k ≠ 0 → dOut g k ≤ b
  regular : ∀ k, m k ≠ 0 → Regular (tOut g k) ρ
  gap : ∀ k, m k ≠ 0 → height (tOut g k) 0 - height (tOut g k) i + 200*b ≤ Q


variable [DiscreteTopology Γ] [CompactSpace (Z Γ)] {A : Cutoffs Γ}
    {V : Buffer A} {r b ρ Q : ℝ} {i : Fin 7} {B : Cell} {m : C(K, ℝ)}
    {g x y : G 7} {p : P}

def amp (A : Cutoffs Γ) (g : G 7) (m : C(K, ℝ)) (x : G 7) (p : P) : ℂ :=
  Kernel.source A x * m (kPart x) * A.ξ (endPoint g x p)

def env (V : Buffer A) (R r : ℝ) (B : Cell) (g x : G 7) (p : P) : ℝ :=
  V.χ.val (pPart x) * tube R r B g (kPart x) * V.ξ.val (endPoint g x p)

theorem env_nonneg : 0 ≤ env V R r B g x p :=
  mul_nonneg (mul_nonneg (V.χ.nonneg _) (mask_nonneg _ _)) (V.ξ.nonneg _)

theorem amp_active (h : amp A g m x p ≠ 0) :
    pPart x ∈ tsupport A.χ ∧ m (kPart x) ≠ 0 ∧ endPoint g x p ∈ tsupport A.ξ := by
  exact ⟨source_support A (show Kernel.source A x ≠ 0 from fun hz =>
    h (by simp [amp, hz])), fun hz => h (by simp [amp, hz]),
    subset_tsupport _ (show A.ξ (endPoint g x p) ≠ 0 from fun hz => h (by simp [amp, hz]))⟩

structure Zone (V : Buffer A) (R r : ℝ) (B : Cell) (g x : G 7) (p : P) : Prop where
  src : 1 ≤ V.χ.val (pPart x)
  tgt : 1 ≤ V.ξ.val (endPoint g x p)
  cell : tube R r B g (kPart x) = 1

theorem Zone.one (h : Zone V R r B g x p) : 1 ≤ env V R r B g x p := by
  rw [env, h.cell, mul_one]
  exact one_le_mul_of_one_le_of_one_le h.src h.tgt


namespace Ready
variable (h : Ready w i B g m r b ρ Q) (hf : Fixed V b)
include h hf

theorem valid (ha : amp A g m x p ≠ 0) : Valid i g x p b ρ Q := by
  obtain ⟨hx,hm,hy⟩ := amp_active ha
  exact ⟨hf.region _ (Or.inl (V.mem_U (V.src_one hx))),
    hf.region _ (Or.inr (V.mem_W (V.tgt_one hy))), h.defect _ hm,
    h.regular _ hm, h.gap _ hm⟩

omit hf in
theorem zone (V : Buffer A) (ha : amp A g m x p ≠ 0) : Zone V R r B g x p := by
  obtain ⟨hx,hm,hy⟩ := amp_active ha
  exact ⟨V.src_one hx,V.tgt_one hy,mask_one (le_trans (h.cell _ hm).1 (by linarith))⟩

theorem pair (hz : Zone V R r B g x p) (hz' : Zone V R r B g y p)
    (hx : Near b y x) (hy : Near b (endPoint g y p) (endPoint g x p)) (hR : 7*R ≤ b) :
    PairEst (Real.exp (5*b)) 1 (Real.exp (-110*b)) (amp A g m x p) (amp A g m y p) := by
  have hb := hf.toLarge
  have hl : Real.exp (-170*b) ≤ Real.exp (-110*b) :=
    Real.exp_le_exp.mpr (by linarith [hb.pos])
  have hs := (hf.src x (V.mem_U hz.src) y (V.mem_U hz'.src)).enlarge (hx.diff.trans hl)
  have ht := (hf.tgt _ (subset_tsupport _ (ne_of_gt (zero_lt_one.trans_le hz.tgt)))
    _ (subset_tsupport _ (ne_of_gt (zero_lt_one.trans_le hz'.tgt)))).enlarge (hy.diff.trans hl)
  have he : 1 ≤ Real.exp b := Real.one_le_exp_iff.mpr hb.pos.le
  have hm := PairEst.ofReal ((h.abs (kPart x)).trans he) ((h.abs (kPart y)).trans he)
    (h.lip _ _ (near_close hb hR hx hy))
  refine ((hs.mul_right hm).mul_right ht).mono zero_le_one (Real.exp_pos _).le ?_
  refine (exp_product (exp_product hb.two (exp_product (exp_product hb.two
    le_rfl (Real.exp_pos b).le) le_rfl (Real.exp_pos b).le) (by positivity))
    le_rfl (Real.exp_pos b).le).trans_eq ?_
  congr 1
  ring

end Ready
end KLP.Moving
