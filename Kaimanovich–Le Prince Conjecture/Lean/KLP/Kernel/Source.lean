import KLP.Kernel.Target

/-! The scalar multiplying the separated target, and variation in the
source variable before summing its representatives. -/

open KLP.Haar KLP.Shell KLP.Exterior Set
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

theorem lip_weight : FlatLip (fun x => weight (pPart x)) := by
  refine ⟨(continuous_weight 7).comp (continuous_pPart 7), fun hK => ?_⟩
  obtain ⟨B,hB,hb⟩ := compact_sizes hK
  exact ⟨_, ratioRate_nonneg (zero_le_one.trans hB), fun x hx y hy =>
    weight_ratio hB (hb _ hx).1 (hb _ hy).2⟩

theorem lip_delta : FlatLip (fun x => delta (weight (pPart x))) := by
  refine ⟨(continuous_delta 7).comp lip_weight.cont, fun hK => ?_⟩
  obtain ⟨D,hD,hd⟩ := lip_weight.lip hK
  refine ⟨12*D,by positivity,fun x hx y hy => ?_⟩
  rw [Real.norm_eq_abs, mul_assoc]
  exact (abs_delta_sub_le _ _).trans (mul_le_mul_of_nonneg_left (hd _ hx _ hy) (by norm_num))

theorem FlatLip.rexp {f : G 7 → ℝ} (hf : FlatLip f) : FlatLip (fun x => Real.exp (f x)) := by
  refine ⟨hf.cont.rexp, fun hK => ?_⟩
  obtain ⟨D,hD,hd⟩ := hf.lip hK
  obtain ⟨B,hB,hb⟩ := compact_bound hK hf.cont.rexp
  have he (x) (hx) : Real.exp (f x) ≤ B := (le_abs_self _).trans (hb x hx)
  refine ⟨B*D,by positivity,fun x hx y hy => ?_⟩
  rw [Real.norm_eq_abs, mul_assoc]
  exact (exp_diff_le (he x hx) (he y hy)).trans
    (mul_le_mul_of_nonneg_left (hd x hx y hy) (zero_le_one.trans hB))

theorem FlatLip.ofReal {f : G 7 → ℝ} (hf : FlatLip f) : FlatLip (fun x => (f x : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp hf.cont, fun hK => ?_⟩
  obtain ⟨D,hD,hd⟩ := hf.lip hK
  refine ⟨D,hD,fun x hx y hy => ?_⟩
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact hd x hx y hy

theorem flatLip_complex_pairs {f : G 7 → ℂ} (hf : FlatLip f)
    {K : Set (G 7)} (hK : IsCompact K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ K, ∀ y ∈ K, PairEst D 1 ‖flat y - flat x‖ (f x) (f y) := by
  obtain ⟨B,hB,hb⟩ := compact_bound hK hf.cont
  obtain ⟨A,hA,ha⟩ := hf.lip hK
  refine ⟨max A B,hB.trans (le_max_right _ _),fun x hx y hy => ?_⟩
  constructor <;> rw [mul_one]
  · exact (hb x hx).trans (le_max_right _ _)
  · exact (hb y hy).trans (le_max_right _ _)
  exact (ha y hy x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
  {C : Cutoffs Γ} {τ : positive 7 →* ℂ} {R L A B D : ℝ} {w : Walk Γ R L}

theorem source_lip (hC : RegularCutoffs Γ C) : FlatLip (source C) :=
  (hC.χ.ofReal.mul lip_delta.rexp.ofReal).mul (flatLip_const _)

theorem source_compact (C : Cutoffs Γ) : HasCompactSupport (source C) :=
  HasCompactSupport.of_support_subset_isCompact (compact_pPart_preimage C.compact_χ)
    (source_support C)

theorem local_pair {K : Set (G 7)} (H : TargetBound K R L D (target C τ w))
    {x x' : G 7} (hx : x ∈ K) (hx' : x' ∈ K)
    (hs : PairEst B 1 ‖flat x' - flat x‖ (source C x) (source C x'))
    (p : positive 7) (y : Z Γ) {u v : positive 7} {h : G 7}
    (hu : inc u.val ≤ 1) (hv : inc v.val ≤ 1) (hh : inc h ≤ 1) :
    PairEst (2*B*D) (damped R L p) (‖flat x' - flat x‖ + inc u.val + inc v.val + inc h)
      (C.localKernel τ w.p x p y) (C.localKernel τ w.p x' (u*p*v) (zAct y h)) := by
  rw [local_eq, local_eq]
  refine (PairEst.enlarge hs ?_).mul_left (H.pair _ hx _ hx' p y hu hv hh)
  linarith [inc_nonneg u.val, inc_nonneg v.val, inc_nonneg h]

theorem exists_kernel_bounds (hC : RegularCutoffs Γ C) (A : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {R L : ℝ} {w : Walk Γ R L}, Bounds w A →
      ∀ {τ : positive 7 →* ℂ}, UnitPhase τ A → KernelBound R L D (C.kernel τ w.p) := by
  have hk := compact_pPart_preimage C.compact_χ
  obtain ⟨r⟩ := Reps.exists_reps Γ hk
  obtain ⟨H,hH,ht⟩ := exists_target_bounds hC A (r.compact.union hk)
  obtain ⟨B,hB,hb⟩ := flatLip_complex_pairs (source_lip hC) r.compact
  let D := max H (r.s.card * (2*B*H*r.B))
  have hd : H ≤ D := le_max_left _ _
  have he : 1 ≤ D := hH.trans hd
  refine ⟨D,he,fun {R L w} hw {τ} hτ => ?_⟩
  have Ht := ht hw hτ
  refine ⟨he, ?_, ?_⟩
  · intro z p y h
    obtain ⟨x,_,hx⟩ := exists_rep_ne_zero Γ (f := fun x => C.localKernel τ w.p x p y) h
    have hx' := C.localKernel_supported τ w.p (p,y) hx
    have ht' : target C τ w x p y ≠ 0 := fun h0 => hx (by rw [local_eq, h0, mul_zero])
    exact (Ht.shell x (Or.inr hx') p y ht').trans (add_le_add le_rfl hd)
  intro z p y g h u v hg hu hv hh
  obtain ⟨x,hx,h1,h2⟩ := r.pair (E := ℂ) z hg
  have hu' := inc_nonneg u.val
  have hv' := inc_nonneg v.val
  have hg' := inc_nonneg g
  have hh' := inc_nonneg h
  rw [Cutoffs.kernel, Cutoffs.kernel, h1 _ (C.localKernel_supported τ w.p (p,y)),
    h2 _ (C.localKernel_supported τ w.p (u*p*v,zAct y h))]
  refine PairEst.mono (D := r.s.card * (2*B*H*r.B))
    (PairEst.sum ?_) (damped_nonneg _ _ _) (by positivity) (le_max_right _ _)
  intro γ hγ
  obtain ⟨hk,hk',hm⟩ := hx _ hγ
  refine (local_pair Ht (Or.inl hk) (Or.inl hk') (hb _ hk _ hk') p y hu hv hh).scale
    r.one_le ?_
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add hm (le_mul_of_one_le_left hu' r.one_le))
    (le_mul_of_one_le_left hv' r.one_le)) (le_mul_of_one_le_left hh' r.one_le)

end KLP.Kernel
