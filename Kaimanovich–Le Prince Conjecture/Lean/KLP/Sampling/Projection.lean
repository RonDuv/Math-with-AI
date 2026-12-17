import KLP.Sampling.Region
import KLP.Haar.PeriodLemmas
import KLP.Shell.Counting
import KLP.Kernel.Mask

/-! Multiplicity on the quotient from the input packing estimate. -/

open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel MeasureTheory Set
open scoped KLP.Haar.Borel Classical
set_option autoImplicit false
noncomputable section
namespace KLP.Sampling

variable {Γ : Subgroup (G 7)} {C : ℝ}

theorem packing_card (hC : Packing Γ C) {L : ℝ} (hL : 1 ≤ L)
    (s : Finset Γ) (hs : ∀ γ ∈ s, ‖kappa γ.val‖ ≤ L) :
    (s.card : ℝ) ≤ C * Real.exp (18*L) := by
  let S := s.image (fun γ => γ.val)
  have hs₁ : ∀ g ∈ S, g ∈ Γ := fun _ hg => by
    obtain ⟨γ,_,rfl⟩ := Finset.mem_image.mp hg
    exact γ.property
  have hs₂ : ∀ g ∈ S, ‖kappa g‖ ≤ L := fun _ hg => by
    obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hg
    exact hs _ hγ
  have ha (g : G 7) (hg : g ∈ S) : ‖sigma g 1 - 0‖ ≤ L + dIn g 1 := by
    rw [sub_zero]
    exact ((sigma_bound _ _).trans (hs₂ _ hg)).trans (le_add_of_nonneg_right (dIn_nonneg _ _))
  have hp := hC.input S hs₁ 1 0 hL ha
  have hS : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
  have hl : 0 ≤ L := zero_le_one.trans hL
  have hc := zero_le_one.trans hC.one_le
  refine (mul_le_mul_iff_left₀ (Real.exp_pos (-12*L))).mp ?_
  calc
    _ = ∑ _ ∈ S, Real.exp (-12*L) := by rw [Finset.sum_const,nsmul_eq_mul,hS]
    _ ≤ C*L^6 := by
      refine le_trans (Finset.sum_le_sum fun g hg => Real.exp_le_exp.mpr ?_) hp
      have h := (le_abs_self _).trans (delta_abs_le (kappa g))
      linarith [hs₂ _ hg, dIn_nonneg g 1]
    _ ≤ _ := by
      rw [mul_assoc,← Real.exp_add,show (18:ℝ)*L + -12*L = 6*L by ring]
      have he : Real.exp (6*L) = Real.exp L ^ 6 := by simpa using Real.exp_nat_mul L 6
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hl (by linarith [Real.add_one_le_exp L]) _) hc

def regionMask (b : ℝ) (g : G 7) := mask b ‖kappa g‖

theorem regionMask_continuous (b : ℝ) : Continuous (regionMask b) :=
  (continuous_mask _).comp continuous_kappa.norm

theorem regionMask_support {b : ℝ} {g : G 7} (h : regionMask b g ≠ 0) :
    ‖kappa g‖ ≤ b+1 :=
  (not_le.mp (fun hn => h (mask_zero hn))).le

theorem regionMask_compact (b : ℝ) : HasCompactSupport (regionMask b) :=
  HasCompactSupport.of_support_subset_isCompact (gRegion_compact (b+1))
    fun _ => regionMask_support

variable [DiscreteTopology Γ]

theorem period_regionMask (hC : Packing Γ C) {b : ℝ} (hb : 0 ≤ b) (z : Z Γ) :
    period Γ (regionMask b) z ≤ C * Real.exp (36*(b+1)) := by
  by_cases h : ∃ x, invProj Γ x = z ∧ regionMask b x ≠ 0
  · obtain ⟨x,rfl,hx⟩ := h
    let K := {g : G 7 | ‖kappa g‖ ≤ b+1}
    have hc : IsCompact K := gRegion_compact _
    have ht := finite_translates Γ hc hc
    let s := ht.toFinset
    have he (γ : Γ) (hγ : γ ∉ s) : regionMask b (γ • x) = 0 :=
      Classical.byContradiction fun hn => hγ (ht.mem_toFinset.mpr
        ⟨x,regionMask_support hx,regionMask_support hn⟩)
    have hs (γ : Γ) (hγ : γ ∈ s) : ‖kappa γ.val‖ ≤ (b+1)+(b+1) := by
      obtain ⟨y,hy,hγ'⟩ := ht.mem_toFinset.mp hγ
      have hu := kappa_subadd (γ.val*y) y⁻¹
      rw [mul_inv_cancel_right,gauge.inv_norm] at hu
      exact hu.trans (add_le_add hγ' hy)
    rw [period_eq_sum Γ he]
    refine le_trans (Finset.sum_le_sum fun γ _ => mask_le_one _ _) ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact (packing_card hC (by linarith : 1 ≤ (b+1)+(b+1)) s hs).trans_eq
      (by rw [show (18:ℝ)*((b+1)+(b+1))=36*(b+1) by ring])
  push Not at h
  rw [period_eq_zero Γ h]
  exact mul_nonneg (zero_le_one.trans hC.one_le) (Real.exp_pos _).le

variable [CompactSpace (Z Γ)]

theorem projection_bound (hC : Packing Γ C) {b : ℝ} (hb : 0 ≤ b) (f : Z Γ → ℝ)
    (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) :
    (∫ x, regionMask b x * f (invProj Γ x) ∂haarG 7) ≤
      covol Γ * (C * Real.exp (36*(b+1))) * ∫ z, f z ∂dz Γ := by
  have hc : Continuous (fun x => regionMask b x * f (invProj Γ x)) := (regionMask_continuous b).mul (hf.comp (continuous_invProj Γ))
  have hk : HasCompactSupport (fun x => regionMask b x * f (invProj Γ x)) :=
    IsCompact.of_isClosed_subset (regionMask_compact b) (isClosed_tsupport _)
      tsupport_mul_subset_left
  have he := integral_period Γ hc hk
  rw [smul_eq_mul,← div_eq_inv_mul, eq_div_iff (covol_pos Γ).ne'] at he
  rw [← he,mul_comm _ (covol Γ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (covol_pos Γ).le
  rw [← integral_const_mul]
  have h₁ := continuous_period Γ hc hk
  have h₂ : Continuous (fun z => (C * Real.exp (36*(b+1))) * f z) := (continuous_const (y := C * Real.exp (36*(b+1)))).mul hf
  apply integral_mono (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro z
  rw [period_mul_right]
  exact mul_le_mul_of_nonneg_right (period_regionMask hC hb z) (hn z)

end KLP.Sampling
