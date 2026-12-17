import KLP.Kernel.Pair
import KLP.Kernel.Representatives
import KLP.Haar.Amplitude

/-! A bound for a function on the compact quotient and its first right
differences, and the induced bounds for vectors and multipliers. -/

open KLP.Haar MeasureTheory Set
open scoped KLP.Haar.Borel ComplexConjugate

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} {D E : ℝ}

structure ZBound (D : ℝ) (f : Z Γ → ℂ) : Prop where
  nonneg : 0 ≤ D
  val : ∀ z, ‖f z‖ ≤ D
  move : ∀ z g, inc g ≤ 1 → ‖f (zAct z g) - f z‖ ≤ D * inc g

namespace ZBound

variable {f g : Z Γ → ℂ}

theorem of_pair (hD : 0 ≤ D)
    (h : ∀ z u, inc u ≤ 1 → PairEst D 1 (inc u) (f z) (f (zAct z u))) :
    ZBound D f := by
  refine ⟨hD,fun z => ?_,fun z u hu => ?_⟩
  · simpa only [mul_one] using (h z 1 (by simp)).val
  simpa only [mul_one] using (h z u hu).diff

theorem pair (h : ZBound D f) (z : Z Γ) (u : G 7) (hu : inc u ≤ 1) :
    PairEst D 1 (inc u) (f z) (f (zAct z u)) := by
  constructor <;> rw [mul_one]
  · exact h.val _
  · exact h.val _
  exact h.move z _ hu

theorem mono (h : ZBound D f) (hDE : D ≤ E) : ZBound E f :=
  ⟨h.nonneg.trans hDE,fun z => (h.val z).trans hDE,
    fun z u hu => (h.move z u hu).trans (mul_le_mul_of_nonneg_right hDE (inc_nonneg _))⟩

theorem full (h : ZBound D f) (z : Z Γ) (u : G 7) :
    ‖f (zAct z u) - f z‖ ≤ 2 * D * inc u := by
  have hd := h.nonneg
  rcases le_total (inc u) 1 with hu|hu
  · exact (h.move z u hu).trans
      (mul_le_mul_of_nonneg_right (by linarith) (inc_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add (h.val _) (h.val _)).trans
    ((two_mul D).symm.le.trans (le_mul_of_one_le_right (by positivity) hu)))

theorem mul (hf : ZBound D f) (hg : ZBound E g) : ZBound (2*D*E) (fun z => f z * g z) :=
  of_pair (mul_nonneg (mul_nonneg (by norm_num) hf.nonneg) hg.nonneg) fun z u hu =>
    (hf.pair z u hu).mul_right (hg.pair z u hu)

theorem conjugate (hf : ZBound D f) : ZBound D (fun z => conj (f z)) := by
  refine ⟨hf.nonneg, fun z => ?_, fun z u hu => ?_⟩
  · rw [Complex.norm_conj]
    exact hf.val _
  rw [← map_sub, Complex.norm_conj]
  exact hf.move _ _ hu

end ZBound

theorem Reps.period_bound {L : Set (G 7)} (r : Reps Γ L)
    {f : G 7 → ℂ} (hf : Function.support f ⊆ L) (hd : 0 ≤ D)
    (h : ∀ x ∈ r.K, ∀ y ∈ r.K, PairEst D 1 ‖flat y - flat x‖ (f x) (f y)) :
    ZBound (r.s.card * (D * r.B)) (period Γ f) := by
  have := r.pos
  refine ZBound.of_pair (by positivity) fun z u hu => ?_
  obtain ⟨x,hx,h1,h2⟩ := r.pair (E := ℂ) z hu
  rw [h1 _ hf, h2 _ hf]
  refine PairEst.sum fun γ hγ => ?_
  exact (h _ (hx γ hγ).1 _ (hx γ hγ).2.1).scale r.one_le (hx γ hγ).2.2

variable [DiscreteTopology Γ] [CompactSpace (Z Γ)]

theorem norm_asL2_le (f : C(Z Γ, ℂ)) : ‖asL2 Γ f‖ ≤ ‖f‖ := by
  refine ((asL2 Γ).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  unfold asL2
  refine (ContinuousMap.toLp_norm_le _).trans ?_
  simp [measureUnivNNReal]

namespace ZBound

variable {f : C(Z Γ, ℂ)} (hf : ZBound D (f : Z Γ → ℂ))

include hf

omit [DiscreteTopology Γ] in
theorem norm_le : ‖f‖ ≤ D := (ContinuousMap.norm_le _ hf.nonneg).mpr hf.val

theorem L2_le : ‖asL2 Γ f‖ ≤ D := (norm_asL2_le _).trans hf.norm_le

theorem L2_lip (u : G 7) (hu : inc u ≤ 1) :
    ‖asL2 Γ f - translate Γ u (asL2 Γ f)‖ ≤ D * inc u := by
  rw [translate_asL2, ← map_sub]
  refine (norm_asL2_le _).trans
    ((ContinuousMap.norm_le _ (mul_nonneg hf.nonneg (inc_nonneg _))).mpr fun z => ?_)
  rw [ContinuousMap.sub_apply, norm_sub_rev]
  exact hf.move z u hu

theorem multiplier_le : ‖multiplier (dz Γ) f‖ ≤ D :=
  (multiplier_norm_le _ _).trans hf.norm_le

theorem commutator (u : G 7) (v : ZL2 Γ) :
    ‖translate Γ u (multiplier (dz Γ) f v) -
      multiplier (dz Γ) f (translate Γ u v)‖ ≤ 2 * D * inc u * ‖v‖ := by
  rw [← LinearIsometryEquiv.norm_map (translate Γ u) v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hm := (zAct_preserving Γ u).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub (translate Γ u (multiplier (dz Γ) f v))
      (multiplier (dz Γ) f (translate Γ u v)),
    translate_ae Γ u (multiplier (dz Γ) f v), hm.ae (multiplier_ae (dz Γ) f v),
    multiplier_ae (dz Γ) f (translate Γ u v), translate_ae Γ u v] with z h0 h1 h2 h3 h4
  rw [h0, Pi.sub_apply, h1, h2, h3, h4, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hf.full _ _) (norm_nonneg _)

end ZBound
end KLP.Kernel
