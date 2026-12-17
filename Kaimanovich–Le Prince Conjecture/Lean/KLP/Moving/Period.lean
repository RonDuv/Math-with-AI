import KLP.Prefix.Chart
import KLP.Haar.Kernel

/-! Pointwise comparison descends to the quotient even if the two chart
representatives are different translates. -/
open KLP.Haar KLP.Prefix MeasureTheory Set
open scoped KLP.Haar.Borel
set_option autoImplicit false
noncomputable section
namespace KLP.Moving

variable {Γ : Subgroup (G 7)} [DiscreteTopology Γ] [CompactSpace (Z Γ)]
    {A : Cutoffs Γ}

theorem eval_period (X : Chart A) {x : G 7} {z : Z Γ} (hx : A.Represents z x) :
    X.map z = X.val x := hx.period_eq X.supp

theorem norm_val_le (X : Chart A) (x : G 7) : ‖X.val x‖ ≤ ‖X.map (invProj Γ x)‖ := by
  by_cases h : X.val x = 0
  · rw [h,norm_zero]
    exact norm_nonneg _
  exact ((congrArg norm (X.map_eval (X.supp h))).symm).le

theorem compare_period (X U W : Chart A) {Y : G 7 → ℂ}
    (hY : Function.support Y ⊆ pPart ⁻¹' A.U) (w : G 7)
    {a H : ℝ}
    (h : ∀ x, ‖X.val (x*w) - Y x‖ ≤ a * (‖U.val (x*w)‖ + H * ‖W.val x‖))
    (z : Z Γ) :
    ‖X.map (zAct z w) - period Γ Y z‖ ≤
      a * (‖U.map (zAct z w)‖ + H * ‖W.map z‖) := by
  obtain ⟨k,u,hx⟩ := A.exists_rep z
  obtain ⟨l,v,hy⟩ := A.exists_rep (zAct z w)
  set x := k.val*u.val
  set y := l.val*v.val
  rw [eval_period X hy,hx.period_eq hY,eval_period U hy,eval_period W hx]
  by_cases he : x*w=y
  · exact he ▸ h x
  have hm : invProj Γ (x*w) = zAct z w := by rw [invProj_mul,hx.1]
  have hn : invProj Γ (y*w⁻¹) = z := by rw [invProj_mul,hy.1,← zAct_mul,
    mul_inv_cancel,zAct_one]
  have h₁ := h x
  have h₂ := h (y*w⁻¹)
  have h₃ (T : Chart A) : T.val (x*w) = 0 := by
    by_contra h0
    exact he (hy.2 _ hm (T.supp h0))
  have h₄ {f : G 7 → ℂ} (hf : Function.support f ⊆ pPart ⁻¹' A.U) : f (y*w⁻¹) = 0 := by
    by_contra h0
    have h' := hx.2 _ hn (hf h0)
    exact he (by rw [← h', inv_mul_cancel_right])
  rw [h₃ X,h₃ U,zero_sub,norm_neg,norm_zero,zero_add] at h₁
  rw [inv_mul_cancel_right,h₄ hY,h₄ W.supp,sub_zero,norm_zero,mul_zero,add_zero] at h₂
  rw [mul_add]
  exact (norm_sub_le _ _).trans (add_le_add h₂ h₁)

end KLP.Moving
