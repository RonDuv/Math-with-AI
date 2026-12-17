import KLP.Sampling.Projection
import KLP.Sampling.Frame

/-! The integrated trace estimate in inverse triangular coordinates. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Kernel KLP.Spectral MeasureTheory Metric Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Sampling

def frameRadius (b : ℝ) := 2*shiftCost + 6*b

theorem frameRadius_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ frameRadius b :=
  add_nonneg (mul_nonneg (by norm_num) shiftCost_pos.le) (by positivity)

theorem frameRadius_mask {b : ℝ} (hb : 0 ≤ b) (k : rotations 7) {v : NCoords 7}
    (hv : v ∈ closedBall (0 : NCoords 7) (2*Real.exp b)) {t : Weight 7} (ht : t ∈ thickness) :
    regionMask (frameRadius b) (k.val * (unipotent v * a t).val) = 1 := by
  rw [regionMask,kappa_mul_left,Subgroup.coe_mul]
  apply mask_one
  rw [mem_closedBall, dist_zero_right] at hv
  refine (kappa_subadd _ _).trans ?_
  unfold frameRadius
  linarith [unipotent_kappa hb hv, diagonal_kappa (thickness_norm ht)]

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {i : Fin 7} (hi : i ≠ 0) (F : C(Z Γ, ℂ))

def frameValue (b T : ℝ) (k : rotations 7) (v : NCoords 7) :=
  V hi F b T (invProj Γ (k.val * (unipotent v).val))

theorem continuous_frameValue (b T : ℝ) : Continuous (Function.uncurry (frameValue hi F b T)) := by
  have h := (continuous_V hi F b T).comp (continuous_invProj Γ)
  have hp := (coordinates 7).continuous.comp
    ((continuous_id (X := rotations 7)).prodMap (continuous_unipotent 7))
  have hu := h.comp hp
  exact hu

theorem frame_projection {C : ℝ} (hC : Packing Γ C) {b : ℝ} (hb : 0 ≤ b) (T : ℝ) :
    (∫ k, ∫ v in closedBall 0 (2*Real.exp b), frameValue hi F b T k v ∂volume ∂rotationHaar 7) ≤
      Real.exp 12 * (covol Γ * (C * Real.exp (36*(frameRadius b+1))) *
        ∫ z, enlarged hi F b T z ∂dz Γ) := by
  let f := enlarged hi F b T
  let B := frameRadius b
  let test := fun x => regionMask B x * f (invProj Γ x)
  have hc : Continuous f := continuous_enlarged hi F _ _
  have hn : ∀ z, 0 ≤ f z := enlarged_nonneg hi F _ _
  have hc' : Continuous test :=
    (regionMask_continuous _).mul (hc.comp (continuous_invProj Γ))
  have hk' : HasCompactSupport test := IsCompact.of_isClosed_subset (regionMask_compact _)
    (isClosed_tsupport _) tsupport_mul_subset_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (projection_bound hC (frameRadius_nonneg hb) f hc hn) (Real.exp_pos _).le)
  rw [← integral_const_mul]
  have hc'' := (continuous_const (y := Real.exp 12)).mul hc'
  have hk'' : HasCompactSupport (fun x => Real.exp 12 * test x) :=
    IsCompact.of_isClosed_subset hk' (isClosed_tsupport _) tsupport_mul_subset_right
  have hn'' (x : G 7) : 0 ≤ Real.exp 12 * test x :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (mask_nonneg _ _) (hn _))
  refine frame_bound (isCompact_closedBall _ _) hc'' hk'' hn''
    (continuous_frameValue hi F _ _) ?_
  intro k v hv t ht
  dsimp only [test,B,Pi.mul_apply]
  rw [frameRadius_mask hb k hv ht,one_mul,Subgroup.coe_mul,← mul_assoc,invProj_mul Γ
    (k.val * (unipotent v).val)]
  exact diagonal_shift hi F b T _ (thickness_norm ht)


theorem absorb (A P Q D : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ D ≤ C ∧ ∀ b : ℝ, 0 ≤ b →
        A * Real.exp (P + Q*b) ≤ Real.exp (C*(1+b)) := by
  let C := max 1 (max D (max (A+P) Q))
  have h : max D (max (A+P) Q) ≤ C := le_max_right ..
  have ha := (le_max_left (A+P) Q).trans ((le_max_right _ _).trans h)
  have hq := (le_max_right (A+P) Q).trans ((le_max_right _ _).trans h)
  refine ⟨C,le_max_left ..,(le_max_left _ _).trans h,?_⟩
  intro b hb
  refine le_trans (mul_le_mul_of_nonneg_right
    (show A ≤ Real.exp A by linarith [Real.add_one_le_exp A]) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hq hb]

private theorem factors {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ shiftCost ≤ D ∧ ∀ b T B : ℝ, 0 ≤ b → 0 ≤ T →
      Real.exp 12 * (c * (C * Real.exp (36*(frameRadius b+1))) *
        ((rightP 7).real (pRegion (b+shiftCost)) * (T+4 - -4) * B^2)) ≤
        Real.exp (D*(1+b)) * (1+T) * B^2 := by
  let A := 8*c*C*mass
  let P := 12 + 36*(2*shiftCost+1) + (1+13*shiftCost)
  obtain ⟨D,hD,hd,h⟩ := absorb A P 229 shiftCost
  refine ⟨D,hD,hd,?_⟩
  intro b T B hb hT
  have hm := pRegion_mass (add_nonneg hb shiftCost_pos.le)
  have he : T+4 - -4 ≤ 8*(1+T) := by linarith
  have hm₀ := mass_nonneg
  calc
    _ ≤ Real.exp 12 * (c * (C * Real.exp (36*(frameRadius b+1))) *
        (mass * Real.exp (1+13*(b+shiftCost)) * (8*(1+T)) * B^2)) := by
      have ht : 0 ≤ T+4 - -4 := by linarith
      gcongr
    _ = A * Real.exp (P+229*b) * (1+T) * B^2 := by
      rw [show P+229*b = 12 + 36*(frameRadius b+1) + (1+13*(b+shiftCost)) by
        unfold P frameRadius
        ring, Real.exp_add (12 + 36*(frameRadius b+1)), Real.exp_add 12]
      unfold A
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h b hb) (by positivity)) (sq_nonneg _)

theorem trace (Γ : Subgroup (G 7)) [DiscreteTopology Γ] [CompactSpace (Z Γ)] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {i : Fin 7} (hi : i ≠ 0) (F : C(Z Γ, ℂ)) {b T B : ℝ} (_hb : 0 ≤ b)
        (_hT : 0 ≤ T)
        (_h : ∀ p ∈ pRegion (b+C), ∀ s ∈ Icc (-4) (T+4),
           ‖((quotient Γ).rootAct hi).average (cutoff (Real.exp s))
             (translate Γ p.val (asL2 Γ F))‖ ≤ B),
      (∫ k : rotations 7, ∫ v in closedBall (0 : NCoords 7) (2*Real.exp b),
        V hi F b T (invProj Γ (k.val * (unipotent v).val)) ∂volume ∂rotationHaar 7)
        ≤ Real.exp (C*(1+b)) * (1+T) * B^2 := by
  obtain ⟨C,hC⟩ := exists_packing Γ
  have h₀ := zero_le_one.trans hC.one_le
  have hc := covol_pos Γ
  obtain ⟨D,hD,hd,hf⟩ := factors hc.le h₀
  refine ⟨D,hD,?_⟩
  intro i hi F b T B hb hT h
  have hs := integral_potential_le hi F (b := b+shiftCost) (r := -4) (T := T+4) (B := B)
    (by linarith) (fun p hp => h p (le_trans hp (add_le_add le_rfl hd)))
  refine (frame_projection hi F hC hb T).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity)) (Real.exp_pos _).le).trans
      (hf b T B hb hT)

end KLP.Sampling
