import KLP.Kernel.Mean

/-! Strong integration of the centered kernel on arbitrary Hilbert-space
vectors. The averaging operation pairs each target row against the input. -/

open KLP.Haar KLP.Shell MeasureTheory Set
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

structure KernelField (Γ : Subgroup (G 7)) where
  val : Z Γ → positive 7 → Z Γ → ℂ
  cont : Continuous (fun x : Z Γ × positive 7 × Z Γ => val x.1 x.2.1 x.2.2)
  compact : ∃ U : Set (positive 7), IsCompact U ∧ ∀ z p y, val z p y ≠ 0 → p ∈ U

namespace KernelField

variable {Γ : Subgroup (G 7)} (K : KernelField Γ)

def row (p : positive 7) (z : Z Γ) : C(Z Γ, ℂ) :=
  ⟨K.val z p, K.cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

theorem row_cont : Continuous (fun x : positive 7 × Z Γ => K.row x.1 x.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have he : Continuous (fun x : (positive 7 × Z Γ) × Z Γ => (x.1.2,x.1.1,x.2)) :=
    continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)
  exact K.cont.comp he

theorem row_zero {U : Set (positive 7)} (hu : ∀ z p y, K.val z p y ≠ 0 → p ∈ U)
    {p : positive 7} (hp : p ∉ U) (z : Z Γ) : K.row p z = 0 := by
  ext y
  exact Classical.byContradiction fun hn => hp (hu z p y hn)

theorem continuous_diagonal :
    Continuous (fun x : positive 7 × Z Γ => K.val x.2 x.1 (zAct x.2 x.1.val)) := by
  have hc : Continuous (fun x : positive 7 × Z Γ => (x.2,x.1.val)) :=
    continuous_snd.prodMk continuous_fst.subtype_val
  have hm := (continuous_zAct Γ).comp hc
  dsimp only [Function.comp_def] at hm
  have he : Continuous (fun x : positive 7 × Z Γ => (x.2,x.1,zAct x.2 x.1.val)) :=
    continuous_snd.prodMk (continuous_fst.prodMk hm)
  exact K.cont.comp he

variable [DiscreteTopology Γ] [CompactSpace (Z Γ)]

def diagonal : Amplitude Γ where
  val p := ⟨fun z => K.val z p (zAct z p.val),
    K.continuous_diagonal.comp (continuous_const.prodMk continuous_id)⟩
  continuous := ContinuousMap.continuous_of_continuous_uncurry _ K.continuous_diagonal
  compact := by
    obtain ⟨U,hU,hu⟩ := K.compact
    refine HasCompactSupport.of_support_subset_isCompact hU ?_
    intro p hp
    by_contra hn
    apply hp
    ext z
    exact Classical.byContradiction fun he => hn (hu z p (zAct z p.val) he)

theorem diagonal_apply (p : positive 7) (z : Z Γ) :
    K.diagonal.val p z = K.val z p (zAct z p.val) := rfl

def average (v : ZL2 Γ) (p : positive 7) : C(Z Γ, ℂ) :=
  ⟨fun z => pairing Γ v (K.row p z), (pairing Γ v).continuous.comp
    (K.row_cont.comp (continuous_const.prodMk continuous_id))⟩

theorem average_apply (v : ZL2 Γ) (p : positive 7) (z : Z Γ) :
    K.average v p z = pairing Γ v (K.row p z) := rfl

theorem average_cont (v : ZL2 Γ) : Continuous (K.average v) :=
  ContinuousMap.continuous_of_continuous_uncurry _ ((pairing Γ v).continuous.comp K.row_cont)

theorem average_integrable (v : ZL2 Γ) : Integrable (K.average v) (rightP 7) := by
  obtain ⟨U,hU,hu⟩ := K.compact
  apply (K.average_cont v).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact hU fun p hp => ?_
  by_contra hn
  apply hp
  ext z
  rw [average_apply, K.row_zero hu hn z, map_zero]
  rfl

omit [DiscreteTopology Γ] in
theorem row_integrable (z : Z Γ) : Integrable (fun p => K.row p z) (rightP 7) := by
  obtain ⟨U,hU,hu⟩ := K.compact
  have hm : Continuous (fun p => K.row p z) :=
    K.row_cont.comp (continuous_id.prodMk continuous_const)
  apply hm.integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact hU
    fun p hp => Classical.byContradiction fun hn => hp (K.row_zero hu hn z)

def centeredAt (p : positive 7) (v : ZL2 Γ) : ZL2 Γ :=
  K.diagonal.atP p v - asL2 Γ (K.average v p)

theorem integrable_centeredAt (v : ZL2 Γ) :
    Integrable (fun p => K.centeredAt p v) (rightP 7) :=
  (K.diagonal.integrable_atP v).sub ((asL2 Γ).integrable_comp (K.average_integrable v))

def centered (v : ZL2 Γ) : ZL2 Γ := ∫ p, K.centeredAt p v ∂rightP 7

theorem centered_eq (v : ZL2 Γ) :
    K.centered v = K.diagonal.op v - asL2 Γ (∫ p, K.average v p ∂rightP 7) := by
  rw [centered, Amplitude.op_apply, ← (asL2 Γ).integral_comp_comm (K.average_integrable v),
    ← integral_sub (K.diagonal.integrable_atP v) ((asL2 Γ).integrable_comp (K.average_integrable v))]
  rfl

theorem average_bound {p : positive 7} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z y, ‖K.val z p y‖ ≤ B) (v : ZL2 Γ) :
    ‖K.average v p‖ ≤ B * ‖v‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
  exact (pairing_bound Γ v _).trans (mul_le_mul_of_nonneg_right
    ((ContinuousMap.norm_le (K.row p z) hB).mpr (h z)) (norm_nonneg _))

theorem centeredAt_bound {p : positive 7} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z y, ‖K.val z p y‖ ≤ B) (v : ZL2 Γ) :
    ‖K.centeredAt p v‖ ≤ 2 * B * ‖v‖ := by
  have hd : ‖K.diagonal.val p‖ ≤ B := (ContinuousMap.norm_le _ hB).mpr fun z => h z _
  rw [centeredAt, mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((K.diagonal.atP_bound p v).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
    ((norm_asL2_le _).trans (K.average_bound hB h v)))

theorem centered_bound {R L D : ℝ} (hL : 0 < L) (hd : 0 ≤ D)
    (h : ∀ z p y, ‖K.val z p y‖ ≤ D * major R L p) (v : ZL2 Γ) :
    ‖K.centered v‖ ≤ 2 * D * mass * ‖v‖ := by
  rw [centered]
  refine (norm_integral_le_of_norm_le
    ((integrable_major R hL).const_mul (2 * D * ‖v‖)) (.of_forall fun p => ?_)).trans_eq ?_
  · exact (K.centeredAt_bound (mul_nonneg hd (major_nonneg R L p))
      (fun z y => h z p y) v).trans_eq (by ring)
  rw [integral_const_mul, integral_major R hL, mul_right_comm]

end KernelField
end KLP.Kernel
