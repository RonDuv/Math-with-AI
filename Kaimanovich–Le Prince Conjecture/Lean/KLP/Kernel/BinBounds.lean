import KLP.Kernel.Pair
import KLP.Kernel.Windows
import KLP.Kernel.Walk

/-! Bounds after scalar defect localization. Their constants do not depend
on the width or the bin index. -/

open KLP.Haar KLP.Shell KLP.Exterior
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} {R L D W : ℝ}

def maskRate : ℝ := 1 + 48 * profileRate 2

theorem maskRate_one : 1 ≤ maskRate :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (profileRate_nonneg (by norm_num)))

def binRate (D : ℝ) := 2 * maskRate * D

theorem binRate_ge (hD : 0 ≤ D) : D ≤ binRate D :=
  le_mul_of_one_le_left hD (by linarith [maskRate_one])

def weigh (f : positive 7 → ℝ) (F : Z Γ → positive 7 → Z Γ → ℂ)
    (z : Z Γ) (p : positive 7) (y : Z Γ) : ℂ := (f p : ℂ) * F z p y

namespace KernelBound

variable {F : Z Γ → positive 7 → Z Γ → ℂ} (H : KernelBound R L D F)

include H in
theorem weighted {f : positive 7 → ℝ} (hx : ∀ p, |f p| ≤ 1)
    (hd : ∀ p q, |f q - f p| ≤ 2*|defect q - defect p|) :
    KernelBound R L (binRate D) (weigh f F) := by
  have hb := binRate_ge H.pos.le
  refine ⟨H.one_le.trans hb, fun z p y h => ?_, fun z p y g h u v hg hu hv hh => ?_⟩
  · exact (H.shell z p y (fun he => h (by simp [weigh, he]))).trans (add_le_add le_rfl hb)
  refine PairEst.mul_left (PairEst.ofReal ((hx _).trans maskRate_one)
    ((hx _).trans maskRate_one) ?_) (H.pair z p y hg hu hv hh)
  refine (hd _ _).trans ((mul_le_mul_of_nonneg_left (defect_move hu hv p)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have hp := profileRate_nonneg (by norm_num : (0:ℝ) ≤ 2)
  unfold maskRate
  have hg' := inc_nonneg g
  have hh' := inc_nonneg h
  have hu' := inc_nonneg u.val
  have hv' := inc_nonneg v.val
  nlinarith [mul_nonneg hp hg', mul_nonneg hp hh']

include H in
theorem bin (hw : 0 ≤ W) (n : ℕ) :
    KernelBound R L (binRate D) (weigh (Kernel.bin W n) F) := by
  apply H.weighted
  · intro p
    rw [abs_of_nonneg (bin_nonneg hw _ _)]
    exact bin_le_one _ _ _
  exact fun p q => bin_diff _ _ q p

include H in
theorem residual (W : ℝ) (n : ℕ) :
    KernelBound R L (binRate D) (weigh (Kernel.residual W n) F) := by
  apply H.weighted
  · intro p
    rw [abs_of_nonneg (residual_nonneg _ _ _)]
    exact residual_le_one _ _ _
  intro p q
  rw [Kernel.residual, Kernel.residual, sub_sub_sub_cancel_left, abs_sub_comm]
  exact (mask_diff _ _ _).trans (by linarith [abs_nonneg (defect q - defect p)])

variable [DiscreteTopology Γ] [CompactSpace (Z Γ)]

include H in
theorem amplitude_bound {A : Amplitude Γ}
    (he : ∀ p z, A.val p z = F z p (zAct z p.val)) (p : positive 7) :
    ‖A.val p‖ ≤ D * damped R L p := by
  refine (ContinuousMap.norm_le _ (mul_nonneg H.pos.le (damped_nonneg _ _ _))).mpr fun z => ?_
  rw [he]
  exact H.bound _ _ _

variable {C : Cutoffs Γ} {w : Walk Γ R L} {τ : positive 7 →* ℂ}

theorem walk_bound (H : KernelBound R L D (C.kernel τ w.p)) (hτ : Continuous τ)
    (p : positive 7) : ‖(walkAmp C w hτ).val p‖ ≤ D * damped R L p :=
  H.amplitude_bound (walkAmp_val _ _ _) p

theorem walk_norm (H : KernelBound R L D (C.kernel τ w.p)) (hτ : Continuous τ) :
    ‖(walkAmp C w hτ).op‖ ≤ D * mass :=
  norm_op_of_damped w.L_pos H.pos.le (H.walk_bound hτ)

theorem bin_norm (H : KernelBound R L D (C.kernel τ w.p)) (hτ : Continuous τ)
    (hw : 0 ≤ W) (n : ℕ) :
    ‖(binAmp (walkAmp C w hτ) W n).op‖ ≤ D * mass * Real.exp (-((n:ℝ)*W) / 8) :=
  norm_bin_op w.L_pos H.pos.le hw (H.walk_bound hτ) n

theorem residual_norm (H : KernelBound R L D (C.kernel τ w.p)) (hτ : Continuous τ)
    (W : ℝ) (N : ℕ) :
    ‖(residualAmp (walkAmp C w hτ) W N).op‖ ≤ D * mass * Real.exp (-(((N:ℝ)+1)*W) / 8) :=
  norm_residual_op w.L_pos H.pos.le (H.walk_bound hτ) N

end KernelBound

theorem binAmp_diagonal [DiscreteTopology Γ] [CompactSpace (Z Γ)] (C : Cutoffs Γ)
    (w : Walk Γ R L) {τ : positive 7 →* ℂ} (hτ : Continuous τ) (W : ℝ) (n : ℕ)
    (p : positive 7) (z : Z Γ) :
    (binAmp (walkAmp C w hτ) W n).val p z =
      weigh (bin W n) (C.kernel τ w.p) z p (zAct z p.val) := rfl

end KLP.Kernel
