import KLP.Sampling.Region

/-! Joint integration of terminal translates and log bandwidths. -/

open KLP.Haar KLP.Spectral MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Sampling

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {i : Fin 7} (hi : i ≠ 0) (F : C(Z Γ, ℂ))

def potential (b r T : ℝ) (z : Z Γ) :=
  ∫ p in pRegion b, ∫ s in Icc r T, ‖terminal hi F p s z‖^2 ∂volume ∂rightP 7

def V (b T : ℝ) := potential hi F b 0 T

section
omit [DiscreteTopology Γ]
theorem potential_nonneg (b r T : ℝ) (z : Z Γ) : 0 ≤ potential hi F b r T z :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem V_nonneg (b T : ℝ) (z : Z Γ) : 0 ≤ V hi F b T z :=
  potential_nonneg _ _ _ _ _ _

theorem continuous_terminal_sq :
    Continuous (fun x : Z Γ × (positive 7 × ℝ) => ‖terminal hi F x.2.1 x.2.2 x.1‖^2) :=
  (((continuous_terminal hi F).comp continuous_snd).eval continuous_fst).norm.pow 2

theorem continuous_terminal_sq_at (z : Z Γ) :
    Continuous (fun x : positive 7 × ℝ => ‖terminal hi F x.1 x.2 z‖^2) :=
  ((continuous_terminal hi F).eval continuous_const).norm.pow 2

theorem continuous_band (z : Z Γ) (r T : ℝ) :
    Continuous (fun p => ∫ s in Icc r T, ‖terminal hi F p s z‖^2) :=
  continuous_parametric_integral_of_continuous (f := fun p s => ‖terminal hi F p s z‖^2)
    (continuous_terminal_sq_at hi F z) isCompact_Icc

theorem potential_prod (b r T : ℝ) (z : Z Γ) :
    potential hi F b r T z = ∫ x in (pRegion b) ×ˢ (Icc r T),
      ‖terminal hi F x.1 x.2 z‖^2 ∂(rightP 7).prod volume :=
  (setIntegral_prod _ ((continuous_terminal_sq_at hi F z).continuousOn.integrableOn_compact
    ((pRegion_compact b).prod isCompact_Icc))).symm

theorem continuous_potential (b r T : ℝ) : Continuous (potential hi F b r T) := by
  have hc := continuous_parametric_integral_of_continuous (μ := (rightP 7).prod volume)
    (f := fun z x => ‖terminal hi F x.1 x.2 z‖^2) (continuous_terminal_sq hi F)
    ((pRegion_compact b).prod (isCompact_Icc (a:=r) (b:=T)))
  exact hc.congr fun z => (potential_prod hi F b r T z).symm

theorem continuous_V (b T : ℝ) : Continuous (V hi F b T) :=
  continuous_potential hi F b 0 T

end

theorem integral_potential (b r T : ℝ) :
    (∫ z, potential hi F b r T z ∂dz Γ) =
      ∫ x in (pRegion b) ×ˢ (Icc r T), ∫ z, ‖terminal hi F x.1 x.2 z‖^2 ∂dz Γ
        ∂(rightP 7).prod volume := by
  simp_rw [potential_prod]
  refine integral_integral_swap ?_
  rw [← Measure.restrict_univ (μ := dz Γ),Measure.prod_restrict]
  exact (continuous_terminal_sq hi F).continuousOn.integrableOn_compact
    (isCompact_univ.prod ((pRegion_compact b).prod isCompact_Icc))

theorem integral_potential_le {b r T B : ℝ} (hr : r ≤ T)
    (h : ∀ p ∈ pRegion b, ∀ s ∈ Icc r T,
      ‖((quotient Γ).rootAct hi).average (cutoff (Real.exp s))
        (translate Γ p.val (asL2 Γ F))‖ ≤ B) :
    (∫ z, potential hi F b r T z ∂dz Γ) ≤ (rightP 7).real (pRegion b) * (T-r) * B^2 := by
  rw [integral_potential]
  let D := (pRegion b) ×ˢ Icc r T
  let μ := (rightP 7).prod (volume : Measure ℝ)
  have hd : IsCompact D := (pRegion_compact b).prod isCompact_Icc
  have he : μ.real D = (rightP 7).real (pRegion b) * (T-r) := by
    simp only [measureReal_def,D,μ,Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hr)]
  rw [← he,mul_comm _ (B^2)]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const
    (μ := μ) hd.measure_lt_top ?_
  intro x hx
  rw [Real.norm_eq_abs,integral_terminal_sq,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x.1 hx.1 x.2 hx.2) _

end KLP.Sampling
