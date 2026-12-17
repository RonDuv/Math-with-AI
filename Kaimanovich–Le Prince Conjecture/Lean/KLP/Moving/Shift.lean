import KLP.Moving.Amplitude

/-! Displacements on both sides of either compact support. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling KLP.Spectral
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {i : Fin 7} (hi : i ≠ 0) {b ρ Q r s : ℝ} {g x : G 7} {p : P}

theorem Valid.exact_extra (h : Valid i g x p b ρ Q) (hb : Large b) (hρ : 0 ≤ ρ)
    (hs : |s| ≤ Real.exp b)
    (hg : height (tOut g (kPart x)) 0 - height (tOut g (kPart x)) i + 200*b + ρ ≤ Q) :
    inc (exactMove hi p Q s) ≤ Real.exp (-ρ) := by
  obtain ⟨hu,hu'⟩ := pRegion_size h.source
  obtain ⟨hv,hv'⟩ := h.change_size hb
  rw [move_factor hi g x p Q s]
  refine (conjugated (a := -196*b-ρ) hb hv hv' ?_).trans
    (Real.exp_le_exp.mpr (by linarith [hb.pos]))
  refine (inc_adjust hi h.regular hρ hu hu' _).trans ?_
  rw [abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  refine (exp_product hb.two (exp_product (exp_product
    (by rw [← Real.exp_nat_mul] : Real.exp b ^ 2 ≤ Real.exp ((2:ℕ)*b))
    (exp_product hs le_rfl (Real.exp_pos _).le) (by positivity))
    le_rfl (Real.exp_pos _).le) (by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {A : Cutoffs Γ} {V : Buffer A} {R L : ℝ} {w : Walk Γ R L}
    {B : Cell} {m : C(K, ℝ)}

namespace Ready
variable (h : Ready w i B g m r b ρ Q) (hf : Fixed V b) (hR : 1 ≤ R) (hR' : 7*R ≤ b)
    (hρ : 0 ≤ ρ) (hs : |s| ≤ Real.exp b)
include h hf hR hR' hρ hs


theorem shift (ha : amp A g m x p ≠ 0) :
    Zone V R r B g (x*stepRoot hi Q s) p ∧
    ‖amp A g m (x*stepRoot hi Q s) p - amp A g m x p‖ ≤ Real.exp (-100*b) := by
  have hb := hf.toLarge
  have hv := h.valid hf ha
  obtain ⟨hx,hm,hy⟩ := amp_active ha
  have hu := near_of_move hb hv.source ((hv.source_inc hi hb hρ hs).trans
    (Real.exp_le_exp.mpr (by linarith [hb.pos])))
  have ht : Near b (endPoint g (x*stepRoot hi Q s) p) (endPoint g x p) := by
    rw [end_shift]
    exact near_of_move hb hv.target (hv.exact_inc hi hb hρ hs)
  have hz : Zone V R r B g (x*stepRoot hi Q s) p :=
    ⟨V.src _ hx _ (hu.diff.trans hf.margin), V.tgt _ hy _ (ht.diff.trans hf.margin),
      tube_on (w := w) hb hR (h.cell _ hm) (near_close hb hR' hu ht).symm⟩
  refine ⟨hz, (h.pair hf (h.zone V ha) hz hu ht hR').diff.trans ?_⟩
  rw [mul_one, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hb.pos])


theorem amp_diff (x : G 7) (p : P) :
    ‖amp A g m (x*stepRoot hi Q s) p - amp A g m x p‖ ≤
      Real.exp (-100*b) * env V R r B g (x*stepRoot hi Q s) p := by
  by_cases ha : amp A g m x p ≠ 0
  · obtain ⟨hz,hd⟩ := h.shift hi hf hR hR' hρ hs ha
    exact hd.trans (le_mul_of_one_le_right (Real.exp_pos _).le hz.one)
  by_cases ha' : amp A g m (x*stepRoot hi Q s) p ≠ 0
  · obtain ⟨_,hd⟩ := h.shift hi hf hR hR' hρ (s := -s) (by rwa [abs_neg]) ha'
    rw [← stepRoot_inv, mul_inv_cancel_right, norm_sub_rev] at hd
    exact hd.trans (le_mul_of_one_le_right (Real.exp_pos _).le (h.zone V ha').one)
  rw [not_ne_iff.mp ha, not_ne_iff.mp ha', sub_zero, norm_zero]
  exact mul_nonneg (Real.exp_pos _).le env_nonneg

end Ready
end KLP.Moving
