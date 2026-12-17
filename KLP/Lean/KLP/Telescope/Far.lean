import KLP.Telescope.Batch
import KLP.Telescope.Terms
import KLP.Kernel.Triangular

/-! The complement of the final frequency cube is controlled by six
one-dimensional high projections of the full packet. -/
open KLP.Haar KLP.Prefix KLP.Spectral KLP.Moving KLP.Kernel
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {R D M : ℝ}

def tail (A : ℝ) (f : ZL2 Γ) (i : Dir) : ZL2 Γ :=
  (((quotient Γ).column axis_ne).line (axis i)).proj (measurable_high A) f

private theorem proj_ident (U : Action (Coords Dir) (ZL2 Γ)) {s t : Set (Coords Dir)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s = t) (f : ZL2 Γ) :
    U.proj hs f = U.proj ht f := by
  subst t
  rfl

theorem project_tail (hR : 0 < R) (hD : 0 ≤ D) {B : Cell} {i : Dir}
    (hi : D < (B i:ℝ)) (f : ZL2 Γ) :
    project Γ R B (tail (Real.exp (R*D)) f i) = project Γ R B f := by
  have h : shell R B ⊆ (fun x => inner ℝ x (axis i)) ⁻¹' high (Real.exp (R*D)) := by
    intro x hx
    change Real.exp (R*D) ≤ |inner ℝ x (axis i)|
    rw [axis_inner]
    rw [← mem_shell_index hx i] at hi
    have ht : 0 < shellIndex R (x i) := by exact_mod_cast hD.trans_lt hi
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi.le hR.le)).trans
      (shellIndex_lower hR ht)
  rw [project,tail,Action.proj_line,Action.shellProj,Action.proj_proj]
  exact proj_ident _ _ _ (Set.inter_eq_self_of_subset_left h) f

theorem project_sq_le_tail (hR : 0 < R) (hD : 0 ≤ D) {B : Cell}
    (hB : D < ‖label B‖) (f : ZL2 Γ) :
    ‖project Γ R B f‖^2 ≤ ∑ i : Dir, ‖project Γ R B (tail (Real.exp (R*D)) f i)‖^2 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt (pi_norm_le_iff_of_nonneg hD).mpr (not_le.mpr hB))
  change ¬ |(B i:ℝ)| ≤ D at hi
  by_cases hb : B i < 0
  · rw [project,Action.shell_negative _ hR hb,zero_apply,norm_zero]
    exact (by norm_num : (0:ℝ)^2 ≤ 0).trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hi' : D < (B i:ℝ) := by
    rw [abs_of_nonneg (by exact_mod_cast not_lt.mp hb : 0 ≤ (B i:ℝ))] at hi
    exact not_le.mp hi
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i => ‖project Γ R B (tail (Real.exp (R*D)) f i)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [project_tail hR hD hi']

theorem tail_le {f : C(Z Γ,ℂ)} (hf : ZBound M f)
    {A : ℝ} (hA : 0 < A) (i : Dir) :
    ‖tail A (asL2 Γ f) i‖ ≤ 2*M * (firstMoment/(A/2)) := by
  refine Action.norm_proj_high_of_lip _ _ hA fun t => ?_
  rw [SLRep.column_line,SLRep.rootAct_apply,quotient_act,translate_asL2,← map_sub]
  have hm := hf.nonneg
  refine (norm_asL2_le _).trans ((ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_)
  rw [ContinuousMap.sub_apply,norm_sub_rev,← inc_root (axis_ne i) t]
  exact hf.full z _

theorem far_le (hR : 0 < R) (hD : 0 ≤ D) {J : Finset Cell}
    (hJ : ∀ B ∈ J, D < ‖label B‖) {f : C(Z Γ,ℂ)} (hf : ZBound M f) :
    ‖batch R J (fun _ => asL2 Γ f)‖ ≤ 24*firstMoment*M / Real.exp (R*D) := by
  have hM := hf.nonneg
  have hp := firstMoment_nonneg
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [batch_norm_sq]
  refine (Finset.sum_le_sum fun B hB => project_sq_le_tail hR hD (hJ B hB) (asL2 Γ f)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => (batch_const_sum_le R J _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (tail_le hf (Real.exp_pos (R*D)) i) 2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  push_cast
  have h := sq_nonneg (firstMoment*M/Real.exp (R*D))
  apply sub_nonneg.mp
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 480) h using 1
  ring

end KLP.Telescope
