import KLP.Moving.Point

/-! A common positive majorant after enlarging the support of the two
cutoffs. Its input is still a function on the compact quotient. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Prefix KLP.Sampling MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {A : Cutoffs Γ} (V : Buffer A) {R L : ℝ} (w : Walk Γ R L)
    (n : ℕ) (S : Finset (G 7)) (r : ℝ) (B : Cell)

def Buffer.normal : Weighting P where
  val := fun u => V.χ.val u * Real.exp (-delta (weight u))
  cont := V.χ.cont.mul ((continuous_delta _).comp (continuous_weight _)).neg.rexp
  compact := V.χ.compact.mul_right
  nonneg := fun _ => mul_nonneg (V.χ.nonneg _) (Real.exp_pos _).le

def mass (f : Z Γ → ℝ) (k : K) :=
  ∑ g ∈ S, w.term n g k * (tube R r B g k * V.ξ.average f (act g⁻¹ k))

theorem continuous_mass {f : Z Γ → ℝ} (hf : Continuous f) :
    Continuous (mass V w n S r B f) := by
  refine continuous_finsetSum _ fun g _ => (w.term_continuous _ _).mul
    ((continuous_tube _ _ _ _).mul ((V.ξ.continuous_average hf).comp (continuous_act _)))

theorem mass_nonneg {f : Z Γ → ℝ} (hf : ∀ z, 0 ≤ f z) (k : K) :
    0 ≤ mass V w n S r B f k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (w.term_nonneg _ _ _)
    (mul_nonneg (mask_nonneg _ _) (V.ξ.average_nonneg hf _))

variable {f : Z Γ → ℝ}

theorem mass_supp :
    Function.support (fun x : G 7 => ((V.normal.val (pPart x) *
      mass V w n S r B f (kPart x) : ℝ) : ℂ)) ⊆ pPart ⁻¹' V.U := by
  intro x hx
  exact subset_tsupport _ (show V.χ.val (pPart x) ≠ 0 from fun he =>
    hx (by simp [Buffer.normal,he]))

def major (hf : Continuous f) : Chart A where
  val := fun x => ((V.normal.val (pPart x) * mass V w n S r B f (kPart x) : ℝ) : ℂ)
  cont := Complex.continuous_ofReal.comp ((V.normal.cont.comp (continuous_pPart _)).mul
    ((continuous_mass V w n S r B hf).comp (continuous_kPart _)))
  compact := HasCompactSupport.of_support_subset_isCompact
    (compact_pPart_preimage V.compact_U) (mass_supp V w n S r B)
  supp := (mass_supp V w n S r B).trans (preimage_mono V.supp)


theorem major_norm (hf : Continuous f) (hp : ∀ z, 0 ≤ f z) (k : K) (u : P) :
    ‖(major V w n S r B hf).val (k.val*u.val)‖ =
      V.normal.val u * mass V w n S r B f k := by
  simp only [major,kPart_mul,pPart_mul, Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (mul_nonneg (V.normal.nonneg _) (mass_nonneg _ _ _ _ _ _ hp _))

theorem major_ordinary (hf : Continuous f) (hp : ∀ z, 0 ≤ f z) (J : Finset Cell) :
    Ordinary w n S (r+2) 0 J (fun B => major V w n S r B hf) 1 V.normal V.ξ f := by
  classical
  intro k B hB u
  rw [major_norm _ _ _ _ _ _ hf hp, mass, Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_subset (Finset.filter_subset
    (admits R (r+2) 0 B k) S) ?_).symm) (Finset.sum_le_sum ?_)
  · intro g hg hn
    have he : r+2 < ‖rate R (tOut g k) - label B‖ :=
      lt_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hg,h,dOut_nonneg g k⟩))
    have hm : tube R r B g k = 0 := mask_zero (by linarith)
    rw [hm, zero_mul, mul_zero, mul_zero]
  · intro g hg
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mask_le_one _ _) (V.ξ.average_nonneg hp _))
      (V.normal.nonneg _)) (w.term_nonneg _ _ _)


theorem cont_end (g x : G 7) : Continuous (endPoint g x) :=
  (continuous_const (y := g⁻¹)).mul ((continuous_const (y := x)).mul
    (continuous_subtype_val (p := fun z => z ∈ positive 7)))

theorem compact_end {E : Type*} [NormedAddCommGroup E] {φ : G 7 → E}
    (h : HasCompactSupport φ) (g x : G 7) :
    HasCompactSupport (fun p => φ (endPoint g x p)) := by
  rw [← factor x]
  simp only [endpoint_eq]
  exact (compact_fibre h (act g⁻¹ (kPart x))).comp_homeomorph
    (Homeomorph.mulLeft (offset g (kPart x) (pPart x)))

theorem int_price (hf : Continuous f) (g x : G 7) :
    Integrable (Ready.price V R r B f g x) (rightP 7) := by
  refine Continuous.integrable_of_hasCompactSupport
    ((continuous_const.mul (V.ξ.cont.comp (cont_end g x))).mul
      ((hf.comp (continuous_invProj _)).comp (cont_end g x))) ?_
  exact ((compact_end V.ξ.compact g x).mul_left).mul_right

theorem offset_real (g : G 7) (k : K) (u : P) :
    Real.exp (-delta (weight (offset g k u))) =
      Real.exp (-delta (weight u)) * (jacobian g k).toReal := by
  rw [← offset_delta,← mul_assoc, ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem major_formula (hf : Continuous f) (hp : ∀ z, 0 ≤ f z) (x : G 7) :
    ‖(major V w n S r B hf).val x‖ =
      ∑ g ∈ S, w.coeff n g * ∫ p, Ready.price V R r B f g x p ∂rightP 7 := by
  obtain ⟨k,u,rfl⟩ : ∃ (k : K) (u : P), x = k.val*u.val :=
    ⟨_,_,(factor x).symm⟩
  rw [major_norm _ _ _ _ _ _ hf hp, mass,Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Ready.price,env,kPart_mul,pPart_mul,endpoint_eq,mul_assoc,integral_const_mul]
  rw [integral_rightP_left (offset g k u)
    (fun v => V.ξ.val ((act g⁻¹ k).val*v.val) *
      f (invProj Γ ((act g⁻¹ k).val * v.val))), smul_eq_mul, offset_real]
  simp only [Buffer.normal,Walk.term,Weighting.average]
  ring

end KLP.Moving
