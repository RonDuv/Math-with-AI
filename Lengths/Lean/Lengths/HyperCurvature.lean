import Lengths.Boost
import Lengths.CurvStandard
import Lengths.CurvLower

/-! The hyperbolic connection and curvature in spatial coordinates. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped ContDiff
namespace Lengths.Hyp
open Curv
open scoped Curv.Cached

theorem base_standard : StandardJet (jet base 0) :=
  standardJet_of_hyperbolic base_metric.smooth (fun _ _ _ => rfl)

theorem base_compat (x a b c : V) :
    fderiv ℝ base x a b c =
      -(base x a b * base x x c + base x a c * base x x b) := by
  let h : V → ℝ := fun q => 1 + dotL q q
  let p : V → ℝ := fun q => b ⬝ᵥ c - base q b c
  have dh : HasFDerivAt h (dotL x + dotL.flip x) x := by
    simpa [h] using! (dotL.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_add (1 : ℝ)
  have hd := diffAt_of_smooth (base_metric.smooth.contDiffAt (x := x))
  have hb := (hd.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  have dp : DifferentiableAt ℝ p x := (differentiableAt_const _).sub hb
  have he : (fun q => h q * p q) = fun q => dotL.flip b q * dotL.flip c q := by
    funext q
    change (1 + q ⬝ᵥ q) * (b ⬝ᵥ c - gH q b c) = (q ⬝ᵥ b) * (q ⬝ᵥ c)
    rw [gH, sub_sub_cancel, mul_div_cancel₀ _ (time_base_pos q).ne']
  have e := congrArg (fun f : V → ℝ => fderiv ℝ f x a) he
  change fderiv ℝ (fun q => h q * p q) x a =
    fderiv ℝ (fun q => dotL.flip b q * dotL.flip c q) x a at e
  rw [fderiv_fun_mul dh.differentiableAt dp,
      fderiv_fun_mul (dotL.flip b).differentiableAt (dotL.flip c).differentiableAt,
      dh.fderiv] at e
  unfold p at e
  rw [fderiv_fun_sub (differentiableAt_const _) hb] at e
  simp only [h, fderiv_const_apply, ContinuousLinearMap.fderiv, sub_apply, add_apply, zero_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply, dotL_apply, deriv_bilin hd] at e
  rw [dotProduct_comm a x] at e
  simp only [base_apply, gH] at e ⊢
  have hx := (time_base_pos x).ne'
  field_simp at e ⊢
  linear_combination -e

theorem base_connection (x u v : V) :
    connection base x u v = -(base x u v) • x := by
  have hi := (base_metric.pos x).invertible
  apply hi.injective
  ext w
  rw [lower hi, koszul_apply, base_compat, base_compat, base_compat,
      map_smul, smul_apply, smul_eq_mul, base_metric.symm x v u, base_metric.symm x w u,
      base_metric.symm x w v]
  ring

theorem base_origin_curvature (u v : V) :
    base 0 (tensor base 0 u v v) u = (u ⬝ᵥ v)^2 - (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  rw [numerator_eq base_metric.symm base_metric.smooth.contDiffAt
    (base_metric.pos 0).invertible]
  have hz (x y : V) : raise (jet base 0).1 (jet base 0).2.1 x y = 0 := by
    change connection base 0 x y = _
    rw [base_connection, smul_zero]
  simp only [numerator, firstPart, secondPart, hz, map_zero,
    base_standard.2.2, dotProduct_comm v u]
  ring

theorem base_curvature (x u v : V) :
    base x (tensor base x u v v) u = (base x u v)^2 - (base x u u)*(base x v v) := by
  let F := boost x
  have hF : F.act 0 = x := boost_zero x
  obtain ⟨a, rfl⟩ := (F.invertible 0).surjective u
  obtain ⟨b, rfl⟩ := (F.invertible 0).surjective v
  have he := tensor_pullback base_metric (F.smooth (n := ∞)).contDiffAt
    (F.invertible 0) a b b
  rw [F.pullback_base, hF] at he
  have eq (z w : V) : base x (fderiv ℝ F.act 0 z) (fderiv ℝ F.act 0 w) = z ⬝ᵥ w := by
    have e := F.gH_act 0 z w
    rw [hF, gH_zero] at e
    exact e
  rw [← he, eq, eq, eq, eq]
  simpa only [base_apply, gH_zero] using base_origin_curvature a b

end Lengths.Hyp
