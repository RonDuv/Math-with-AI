import KLP.Spectral.Root
import KLP.Spectral.Fixed

/-! Elementary fixed-vector lemma for the concrete SL(d,ℝ) in the target.
A vector fixed by a single one-parameter root subgroup is fixed by the entire group. -/
noncomputable section
open Filter Matrix.SpecialLinearGroup
open scoped Topology ComplexInnerProductSpace

namespace KLP.Spectral

/-- A strongly continuous unitary representation of the target group. -/
structure SLRep (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  act : G d → H ≃ₗᵢ[ℂ] H
  one_act : ∀ f, act 1 f = f
  mul_act : ∀ g h f, act (g*h) f = act g (act h f)
  strong : ∀ f, Continuous fun g ↦ act g f

namespace SLRep
variable {d : ℕ} {i j k l : Fin d} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : SLRep d H)

def rootAct (hij : i ≠ j) : Action ℝ H where
  act t := R.act (root hij t)
  zero_act f := by rw [root_zero, R.one_act]
  add_act s t f := by rw [root_add, R.mul_act]
  strong f := (R.strong f).comp (root_continuous hij)

@[simp] theorem rootAct_apply (hij : i ≠ j) (t : ℝ) (f : H) :
    (R.rootAct hij).act t f = R.act (root hij t) f := rfl

def Fixed (f : H) : Prop := ∀ g, R.act g f = f

def FixedRoot (hij : i ≠ j) (f : H) : Prop := ∀ t, R.act (root hij t) f = f

def Centered (f : H) : Prop := ∀ y, R.Fixed y → ⟪y,f⟫ = 0

private theorem eq_at_zero {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t, t ≠ 0 → u t = v t) : u 0 = v 0 := by
  have he : v =ᶠ[𝓝[≠] (0:ℝ)] u := by
    filter_upwards [self_mem_nhdsWithin] with t ht using (h t ht).symm
  exact tendsto_nhds_unique ((hu.tendsto 0).mono_left nhdsWithin_le_nhds)
    (((hv.tendsto 0).mono_left nhdsWithin_le_nhds).congr' he)

variable {R} {f : H}

theorem FixedRoot.diagonal {hij : i ≠ j} (hf : R.FixedRoot hij f)
    (a : ℝ) (ha : a ≠ 0) : R.act (diag2n hij a ha) f = f := by
  let D := diag2n hij a ha
  let v := fun t ↦ R.act (root hij.symm t) f
  have hv : Continuous v := (R.rootAct hij.symm).strong f
  have he : ‖R.act D (v (a*0)) - f‖ = ‖v 0 - f‖ := by
    apply eq_at_zero (u := fun t ↦ ‖R.act D (v (a*t)) - f‖)
      (v := fun t ↦ ‖v t - f‖)
    · exact (((R.act D).continuous.comp (hv.comp (continuous_const.mul continuous_id))).sub
        continuous_const).norm
    · exact (hv.sub continuous_const).norm
    intro t ht
    unfold D v
    rw [← R.mul_act, ← root_gauss hij a ha t ht, R.mul_act, R.mul_act, hf]
    conv_lhs => rhs; rw [← hf ((a-1)/t)]
    rw [← map_sub, LinearIsometryEquiv.norm_map, hf]
  have hv0 : v 0 = f := by unfold v; rw [root_zero, R.one_act]
  rw [mul_zero, hv0, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at he
  exact he

private theorem fixed_by_contraction (hkl : k ≠ l) (t : ℝ)
    (v : ℝ → ℝ) (hv : Continuous v) (hv0 : v 0 = 0)
    (h : ∀ a : ℝ, a ≠ 0 → ∃ D : G d, R.act D f = f ∧
      root hkl t * D = D * root hkl (v a)) :
    R.act (root hkl t) f = f := by
  let u := fun b ↦ R.act (root hkl b) f
  have hu : Continuous u := (R.rootAct hkl).strong f
  have he : ‖u t - f‖ = ‖u (v 0) - f‖ := by
    apply eq_at_zero (u := fun _ ↦ ‖u t - f‖) (v := fun a ↦ ‖u (v a) - f‖)
      continuous_const (((hu.comp hv).sub continuous_const).norm)
    intro a ha
    obtain ⟨D, hD, hcomm⟩ := h a ha
    calc
      _ = ‖R.act (root hkl t * D) f - R.act D f‖ := by rw [R.mul_act, hD]
      _ = _ := by rw [hcomm, R.mul_act, ← map_sub, LinearIsometryEquiv.norm_map]
  unfold u at he
  rw [hv0, root_zero, R.one_act, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at he
  exact he

theorem FixedRoot.opposite {hij : i ≠ j} (hf : R.FixedRoot hij f) :
    R.FixedRoot hij.symm f := by
  intro t
  refine fixed_by_contraction hij.symm t (fun a ↦ a*(a*t)) (by fun_prop) (by simp) ?_
  intro a ha
  refine ⟨_, hf.diagonal a ha, root_diagonal _ _ _ (diag2n_coe hij a ha) ?_⟩
  simp [hij.symm, ha, mul_comm, mul_assoc, mul_left_comm]

theorem FixedRoot.row {hij : i ≠ j} (hf : R.FixedRoot hij f) (hik : i ≠ k) :
    R.FixedRoot hik f := by
  by_cases h : k = j
  · subst k; exact hf
  intro t
  refine fixed_by_contraction hik t (fun a ↦ a*t) (by fun_prop) (by simp) ?_
  intro a ha
  refine ⟨_, hf.diagonal a⁻¹ (inv_ne_zero ha),
    root_diagonal _ _ _ (diag2n_coe hij a⁻¹ (inv_ne_zero ha)) ?_⟩
  simp [hik.symm, h, ha]

theorem FixedRoot.any {hij : i ≠ j} (hf : R.FixedRoot hij f) (hkl : k ≠ l) :
    R.FixedRoot hkl f := by
  by_cases h : i = k
  · subst k
    exact hf.row hkl
  exact (hf.row h).opposite.row hkl

/-- Mautner's argument plus the elementary matrix induction for SL. -/
theorem FixedRoot.fixed {hij : i ≠ j} (hf : R.FixedRoot hij f) : R.Fixed f := by
  let : Nontrivial (Fin d) := ⟨⟨i,j,hij⟩⟩
  intro g
  apply diagonal_transvection_induction' (fun h ↦ R.act h f = f) g
  · exact fun _ _ hkl _ hc ↦ (hf.any hkl).diagonal _ hc
  · exact fun _ _ hkl t ↦ hf.any hkl t
  · intro A B hA hB
    rw [R.mul_act, hB, hA]

theorem Centered.law_zero [CompleteSpace H] (hf : R.Centered f) (hij : i ≠ j) :
    (R.rootAct hij).law f {0} = 0 := by
  apply (R.rootAct hij).law_zero_of_orthogonal
  exact fun y hy ↦ hf y (FixedRoot.fixed (R := R) (hij := hij) hy)

end SLRep
end KLP.Spectral
