import KLP.Kernel.Packets
import KLP.Kernel.WalkField

/-! The unit phase of a bounded frequency converges to one on the
fixed rotation chart. In particular the integral of the lifted base
stays uniformly away from zero. -/

open KLP.Haar KLP.Shell KLP.Scalar MeasureTheory
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  (C : Cutoffs Γ) {A L : ℝ} {θ : Weight 7} {τ : positive 7 →* ℂ}

def baseMass (hτ : Continuous τ) : ℂ := mean Γ (C.baseVec hτ)

theorem baseMass_zero : baseMass C (continuous_tilt 0) = 1 := by
  rw [baseMass,Cutoffs.baseVec,mean_asL2]
  change (∫ z, C.J (tilt 0) 1 z ∂dz Γ) = 1
  rw [C.integral_J_zero (f := 1) continuous_const]
  simp [Measure.real,rotationHaar_univ]

theorem phase_lift (hL : 0 < L) (hθ : 6*‖θ‖ ≤ A)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : ∀ p ∈ tsupport C.χ, ‖C.χ p‖ ≤ B)
    (hm : ∀ p ∈ tsupport C.χ, ‖weight p‖ ≤ M) (x : G 7) :
    ‖C.liftTerm (tilt (phase L θ)) 1 x - C.liftTerm (tilt 0) 1 x‖ ≤ B * A * M / L := by
  have ha := le_trans (by positivity : 0 ≤ 6*‖θ‖) hθ
  simp only [Cutoffs.liftTerm,Pi.one_apply,mul_one,tilt_zero]
  let p := pPart x
  by_cases hp : C.χ p = 0
  · change ‖(C.χ p : ℂ) * _ - (C.χ p : ℂ)‖ ≤ _
    rw [hp,Complex.ofReal_zero,zero_mul,sub_self,norm_zero]
    positivity
  have hk := subset_tsupport C.χ (show p ∈ Function.support C.χ from hp)
  have hw := wave_lipschitz hL θ (weight p⁻¹) 0
  rw [wave_weight,show wave L θ 0 = 1 by simp [wave], sub_zero,weight_inv,norm_neg] at hw
  rw [← mul_sub_one, norm_mul,Complex.norm_real]
  refine (mul_le_mul (hb p hk) hw (norm_nonneg _) hB).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul hθ (hm p hk) (norm_nonneg _) ha) hL.le) hB).trans_eq ?_
  ring

theorem exists_baseMass_bound (A : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {L : ℝ} {θ : Weight 7}, 0 < L → 6*‖θ‖ ≤ A →
      ‖baseMass C (continuous_tilt (phase L θ)) - 1‖ ≤ D/L := by
  obtain ⟨B,hB,hb⟩ := compact_bound C.compact_χ C.continuous_χ
  obtain ⟨M,hM,hm⟩ := compact_bound C.compact_χ (continuous_weight 7)
  let D := max 1 (B*A*M)
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨D,hd,fun {L θ} hL hθ => ?_⟩
  let F := baseFn C (continuous_tilt (phase L θ))
  let G := baseFn C (continuous_tilt 0)
  rw [← baseMass_zero C]
  change ‖mean Γ (asL2 Γ F) - mean Γ (asL2 Γ G)‖ ≤ _
  rw [← map_sub,← map_sub]
  refine (mean_le Γ _).trans ((norm_asL2_le _).trans
    ((ContinuousMap.norm_le _ (div_nonneg (zero_le_one.trans hd) hL.le)).mpr fun z => ?_))
  obtain ⟨k,u,hx⟩ := C.exists_rep z
  change ‖C.J (tilt (phase L θ)) 1 z - C.J (tilt 0) 1 z‖ ≤ _
  rw [hx.J_eq,hx.J_eq]
  exact (phase_lift C hL hθ (zero_le_one.trans hB) (zero_le_one.trans hM) hb hm _).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) hL.le)

theorem exists_baseMass_lower (A : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {L : ℝ} {θ : Weight 7}, B ≤ L → 6*‖θ‖ ≤ A →
      1/2 ≤ ‖baseMass C (continuous_tilt (phase L θ))‖ := by
  obtain ⟨D,hD,h⟩ := exists_baseMass_bound C A
  refine ⟨2*D,by linarith,fun {L θ} hL hθ => ?_⟩
  have hp : 0 < L := by linarith
  have hh := (h hp hθ).trans ((div_le_iff₀ hp).mpr (by linarith) : D/L ≤ 1/2)
  let a := baseMass C (continuous_tilt (phase L θ))
  have hi := norm_le_norm_add_norm_sub' (1:ℂ) a
  rw [norm_one,norm_sub_rev] at hi
  change 1/2 ≤ ‖a‖
  linarith

end KLP.Kernel
