import KLP.Returns.Motion
import KLP.Spectral

/-! Terminal estimate on the compact quotient. P-regularity and a small low
projection in one root suffice simultaneously for all column roots. -/
noncomputable section
open MeasureTheory KLP.Haar KLP.Kernel KLP.Spectral
open scoped KLP.Haar.Borel

namespace KLP.Returns

theorem root_mem {i j : Fin 7} (hij : i < j) (t : ℝ) :
    root hij.ne t ∈ positive 7 := by
  constructor
  · apply (mem_parabolic _).mpr
    intro a b h
    rw [root_coe, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, ite_eq_right h.ne']
    have hn : ¬(i=a ∧ j=b) := fun ⟨hi,hj⟩ ↦ hij.not_ge (by rw [hi,hj]; exact h.le)
    rw [ite_eq_right hn, add_zero]
  intro a
  rw [root_coe, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply_eq]
  rw [ite_eq_right (show ¬(i=a ∧ j=a) from fun ⟨hi,hj⟩ ↦ hij.ne (hi.trans hj.symm))]
  norm_num

variable (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)]

abbrev colX := (quotient Γ).rootAct (one_ne_zero : (1 : Fin 7) ≠ 0)

def PLip (f : ZL2 Γ) (M : ℝ) : Prop :=
  ∀ u : P, inc u.val ≤ 1 → ‖f - translate Γ u.val f‖ ≤ M * inc u.val

variable {Γ} {p : P} {D M A q : ℝ} {f : ZL2 Γ}


theorem translated_lip (hM : 0 ≤ M) (hf : PLip Γ f M)
    (hp : size p.val ≤ D) (hp' : size p.val⁻¹ ≤ D)
    (u : P) (hu : 49 * D^2 * inc u.val ≤ 1) :
    ‖translate Γ p.val f - translate Γ u.val (translate Γ p.val f)‖ ≤
      49 * D^2 * M * inc u.val := by
  have hD := (size_nonneg _).trans hp
  have hc : inc (p.val⁻¹ * u.val * p.val) ≤ 49 * D^2 * inc u.val := by
    refine (inc_conj p.val u.val).trans (mul_le_mul_of_nonneg_right ?_ (inc_nonneg _))
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp' (by norm_num)) hp
      (size_nonneg _) (by positivity)
  have he : u.val * p.val = p.val * (p⁻¹ * u * p : P).val := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc,
      ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← translate_mul, he, translate_mul, ← map_sub, LinearIsometryEquiv.norm_map]
  exact (hf (p⁻¹ * u * p) (hc.trans hu)).trans
    ((mul_le_mul_of_nonneg_left hc hM).trans_eq (by ring))


private theorem small_cost (hD : 1 ≤ D) (hq : 0 < q)
    (hs : 1400 * D^4 * q ≤ 1) :
    q ≤ 1 ∧ D^2*q ≤ 1/2 ∧ 49*D^2*(3*q) ≤ 1 := by
  have h1 : q ≤ D^2 * q := le_mul_of_one_le_left hq.le (one_le_pow₀ hD)
  have h2 : D^2 * q ≤ D^4 * q :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (show 2 ≤ 4 by decide)) hq.le
  constructor
  · linarith
  constructor <;> linarith

theorem translated_low (hM : 0 ≤ M) (hf : PLip Γ f M)
    (hp : size p.val ≤ D) (hp' : size p.val⁻¹ ≤ D)
    (hD : 1 ≤ D) (hA : 0 < A) (hq : 0 < q)
    (hscale : 1 ≤ A*q^2) (hs : 1400 * D^4 * q ≤ 1) :
    ‖(colX Γ).proj (measurable_low (A*q^3)) (translate Γ p.val f)‖ ≤
      2 * (‖(colX Γ).proj (measurable_low A) f‖ + 2*q*‖f‖ + M*(1400*D^4*q)) := by
  let V := 1/(A*q)
  have hV : 0 < V := by unfold V; positivity
  have hVq : V ≤ q := (div_le_iff₀ (by positivity : 0 < A*q)).mpr (by linarith)
  have he : 2/(A*V) = 2*q := by unfold V; field_simp
  rw [← he]
  apply (colX Γ).norm_proj_low_of_approx _ _ hV hA (by positivity)
  intro v hv
  have hvq : |v| ≤ q := (abs_of_pos hv.1).trans_le (hv.2.trans hVq)
  obtain ⟨h1,h2,-⟩ := small_cost hD hq hs
  have hd : D^2 * |v| ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hvq (sq_nonneg _)).trans h2
  obtain ⟨s,u,heq,ht,hu⟩ := exists_residual p v hp hp' hD hd
  refine ⟨s, ?_, ?_⟩
  · have hv' : |v| ≤ V := (abs_of_pos hv.1).trans_le hv.2
    calc
      _ ≤ (2*D^2*V)*(A*q^3) := by
        exact mul_le_mul_of_nonneg_right
          (ht.trans (mul_le_mul_of_nonneg_left hv' (by positivity))) (by positivity)
      _ = (2*(D^2*q))*q := by unfold V; field_simp
      _ ≤ 1*1 := mul_le_mul (by linarith) h1 hq.le zero_le_one
      _ = 1 := one_mul _
  · change ‖translate Γ (X s) (translate Γ p.val f) -
      translate Γ p.val (translate Γ (X v) f)‖ ≤ _
    rw [← translate_mul, ← translate_mul, heq, translate_mul, ← map_sub,
      LinearIsometryEquiv.norm_map, norm_sub_rev]
    have hu' := hu.trans (mul_le_mul_of_nonneg_left hvq (by positivity))
    exact (hf u (hu'.trans hs)).trans (mul_le_mul_of_nonneg_left hu' hM)


theorem column_low {i : Fin 7} (hi : i ≠ 0) (hM : 0 ≤ M) (hf : PLip Γ f M)
    (hp : size p.val ≤ D) (hp' : size p.val⁻¹ ≤ D)
    (hD : 1 ≤ D) (hA : 0 < A) (hq : 0 < q) (hs : 1400 * D^4 * q ≤ 1) :
    ‖((quotient Γ).rootAct hi).proj (measurable_low (A*q^6)) (translate Γ p.val f)‖ ≤
      ‖(colX Γ).proj (measurable_low (A*q^3)) (translate Γ p.val f)‖ +
        q * (‖f‖ + 3*(49*D^2*M)) := by
  obtain ⟨h1,-,h3⟩ := small_cost hD hq hs
  by_cases he : i = 1
  · subst i
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (colX Γ).norm_proj_mono
    intro ξ hξ
    exact le_trans hξ (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.le h1 (show 3 ≤ 6 by decide)) hA.le)
  have ht : 1 < i := by omega
  have hscale : A*q^6 ≤ A*q^3*q^3 := by exact le_of_eq (by ring)
  rw [← (translate Γ p.val).norm_map f]
  apply quotient_heisenberg Γ ht.ne one_ne_zero hi _ (by positivity) (by positivity)
    hq hscale (by positivity)
  intro t h0 ht'
  let u : P := ⟨_,root_mem ht t⟩
  have hu : inc u.val = t := (inc_root ht.ne t).trans (abs_of_nonneg h0)
  have hh : 49*D^2*inc u.val ≤ 1 := by
    rw [hu]
    exact (mul_le_mul_of_nonneg_left ht' (by positivity)).trans h3
  exact (translated_lip hM hf hp hp' u hh).trans_eq (by rw [hu])


/-- Uniform cutoff bound after a triangular translation along any column root. -/
theorem terminal {i : Fin 7} (hi : i ≠ 0) (hM : 0 ≤ M) (hf : PLip Γ f M)
    (hp : size p.val ≤ D) (hp' : size p.val⁻¹ ≤ D)
    (hD : 1 ≤ D) (hA : 0 < A) (hq : 0 < q) (hscale : 1 ≤ A*q^2)
    {K : ℝ} (hK : 0 < K) (hKA : 2*K ≤ A*q^6) :
    ‖((quotient Γ).rootAct hi).average (cutoff K) (translate Γ p.val f)‖ ≤
      2 * ‖(colX Γ).proj (measurable_low A) f‖ + 3000 * D^4 * q * (‖f‖ + M) := by
  apply (((quotient Γ).rootAct hi).norm_cutoff_le _ hK hKA).trans
  have hD2 : D^2 ≤ D^4 := pow_le_pow_right₀ hD (show 2 ≤ 4 by decide)
  have hD4 : 1 ≤ D^4 := one_le_pow₀ hD
  have hM4 := mul_le_mul_of_nonneg_right hD2 (mul_nonneg hq.le hM)
  have hf4 := mul_le_mul_of_nonneg_right hD4 (mul_nonneg hq.le (norm_nonneg f))
  have hx := norm_nonneg ((colX Γ).proj (measurable_low A) f)
  have hz := mul_nonneg (sq_nonneg D) (mul_nonneg hq.le hM)
  by_cases hs : 1400 * D^4 * q ≤ 1
  · refine (column_low hi hM hf hp hp' hD hA hq hs).trans ?_
    have ht := translated_low hM hf hp hp' hD hA hq hscale hs
    have hy := mul_nonneg hq.le (norm_nonneg f)
    linarith only [ht,hM4,hf4,hz,hy]
  apply (((quotient Γ).rootAct hi).norm_proj_le _ _).trans
  rw [LinearIsometryEquiv.norm_map]
  have ht := mul_le_mul_of_nonneg_right (le_of_not_ge hs) (norm_nonneg f)
  linarith only [ht,hM4,hz,hx,norm_nonneg f]

end KLP.Returns

