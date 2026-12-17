import Lengths.Hyper
import Lengths.CurvPullback

/-! Linear Lorentz transformations and their hyperboloid chart action. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace Lengths.Hyp

def base : Curv.Field := Curv.bundle gH gH_sym

theorem base_apply (x v w : V) : base x v w = gH x v w := rfl

theorem base_metric : Curv.SmoothMetric base := by
  refine ⟨?_, fun x u v => (gH_sym x).1 u v, fun x _ hv => gH_pos x hv⟩
  refine contDiff_iff_contDiffAt.mpr fun x =>
    Curv.smoothAt_clm.mpr fun u => Curv.smoothAt_clm.mpr fun v => ?_
  exact (gH_contDiff u v).contDiffAt

structure Frame where
  L : A ≃L[ℝ] A
  iso : ∀ u v, lor (L u) (L v) = lor u v
  future : ∀ x : V, 0 < (L (pt x)).1

namespace Frame

def act (f : Frame) (x : V) : V := (f.L (pt x)).2

theorem pt_act (f : Frame) (x : V) : pt (f.act x) = f.L (pt x) :=
  pt_of_lor (by rw [f.iso, lor_pt]) (f.future x)

@[fun_prop] theorem smooth (f : Frame) {n : WithTop ℕ∞} : ContDiff ℝ n f.act :=
  (f.L.contDiff.comp smooth_pt).snd

theorem diff (f : Frame) : Differentiable ℝ f.act :=
  (f.smooth (n := ∞)).differentiable (by simp)

theorem tan_act (f : Frame) (x u : V) :
    tan (f.act x) (fderiv ℝ f.act x u) = f.L (tan x u) := by
  have h : pt ∘ f.act = f.L ∘ pt := funext f.pt_act
  have hd := congrArg (fun k : V → A => fderiv ℝ k x u) h
  rw [fderiv_comp x (diff_pt _) (f.diff _), fderiv_comp x (f.L.differentiableAt) (diff_pt _),
     ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
     fderiv_pt, fderiv_pt] at hd
  rw [f.L.fderiv] at hd
  exact hd

theorem gH_act (f : Frame) (x u v : V) :
    gH (f.act x) (fderiv ℝ f.act x u) (fderiv ℝ f.act x v) = gH x u v := by
  rw [← lor_tan, tan_act, tan_act, f.iso, lor_tan]

@[simp] theorem pullback_base (f : Frame) : Curv.pullback base f.act = base := by
  ext x u v
  exact gH_act f x u v

def refl : Frame where
  L := ContinuousLinearEquiv.refl ℝ A
  iso _ _ := rfl
  future := time_pos

@[simp] theorem refl_act : refl.act = id := rfl

def comp (f h : Frame) : Frame where
  L := h.L.trans f.L
  iso u v := by simp only [ContinuousLinearEquiv.trans_apply, f.iso, h.iso]
  future x := by
    simpa only [ContinuousLinearEquiv.trans_apply, pt_act] using f.future (h.act x)

theorem comp_act (f h : Frame) : (f.comp h).act = f.act ∘ h.act := by
  ext x i
  change (f.L (h.L (pt x))).2 i = (f.L (pt (h.act x))).2 i
  rw [h.pt_act]

theorem symm_iso (f : Frame) (u v : A) :
    lor (f.L.symm u) (f.L.symm v) = lor u v := by
  rw [← f.iso, f.L.apply_symm_apply, f.L.apply_symm_apply]

theorem symm_future (f : Frame) (x : V) : 0 < (f.L.symm (pt x)).1 := by
  let y := f.L.symm (pt x)
  have hy : lor y y = -1 := by unfold y; rw [symm_iso, lor_pt]
  by_contra! he
  change y.1 ≤ 0 at he
  have hl : y.1 < 0 := by
    unfold lor at hy
    nlinarith [dot_nn y.2]
  have hny := pt_of_lor (x := -y) (by simpa [lor] using hy) (neg_pos.mpr hl)
  have hpos := f.future (-y).2
  rw [hny, map_neg, Prod.fst_neg] at hpos
  unfold y at hpos
  rw [f.L.apply_symm_apply, pt_fst] at hpos
  linarith [time_pos x]

def symm (f : Frame) : Frame where
  L := f.L.symm
  iso := f.symm_iso
  future := f.symm_future

@[simp] theorem act_symm_act (f : Frame) (x : V) : f.act (f.symm.act x) = x := by
  change (f.L (pt (f.symm.act x))).2 = x
  rw [f.symm.pt_act]
  exact congrArg Prod.snd (f.L.apply_symm_apply (pt x))

@[simp] theorem symm_act_act (f : Frame) (x : V) : f.symm.act (f.act x) = x :=
  f.symm.act_symm_act x

def equiv (f : Frame) : V ≃ V where
  toFun := f.act
  invFun := f.symm.act
  left_inv := f.symm_act_act
  right_inv := f.act_symm_act

theorem inv_deriv (f : Frame) (x u : V) :
    fderiv ℝ f.symm.act (f.act x) (fderiv ℝ f.act x u) = u := by
  have he : f.symm.act ∘ f.act = id := funext f.symm_act_act
  rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp x (f.symm.diff _) (f.diff _), he, fderiv_id]
  rfl

theorem invertible (f : Frame) (x : V) : (fderiv ℝ f.act x).IsInvertible := by
  have hinj : Function.Injective (fderiv ℝ f.act x) :=
    Function.LeftInverse.injective (f.inv_deriv x)
  have hbij := (LinearMap.injective_iff_surjective (f := (fderiv ℝ f.act x).toLinearMap)).mp hinj
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ f.act x).toLinearMap
    ⟨hinj, hbij⟩).toContinuousLinearEquiv, rfl⟩

end Frame
end Lengths.Hyp
