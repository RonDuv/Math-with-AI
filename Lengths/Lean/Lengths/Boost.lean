import Lengths.Frame

/-! A constructive choice of centered frame, using the Lorentzian line reflection
in the vector p(0) + p(x). This avoids a choice of spatial basis at every point. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace Lengths.Hyp

theorem lor_add_left (x y z : A) : lor (x + y) z = lor x z + lor y z := by
  rw [lor_comm, lor_add, lor_comm z x, lor_comm z y]

theorem lor_sub_left (x y z : A) : lor (x - y) z = lor x z - lor y z := by
  rw [lor_comm, lor_sub, lor_comm z x, lor_comm z y]

theorem lor_smul_left (x y : A) (r : ℝ) : lor (r • x) y = r * lor x y := by
  rw [lor_comm, lor_smul, lor_comm]

@[simp] theorem lor_o (x : A) : lor (pt 0) x = -x.1 := by simp [lor]

theorem lor_nondeg (v : A) (h : ∀ u, lor v u = 0) : v = 0 := by
  have h0 := h (pt 0)
  rw [lor_comm, lor_o, neg_eq_zero] at h0
  refine Prod.ext h0 ?_
  have hv := h v
  simp only [lor, h0, zero_mul, sub_zero, dotProduct_self_eq_zero] at hv
  exact hv

theorem future_of_pair {x y : A} (hl : lor x x = -1) (hy : 0 < y.1)
    (hy' : lor y y = -1) (hp : lor x y < 0) : 0 < x.1 := by
  rw [← pt_of_lor hy' hy] at hp
  by_contra! h
  have hx : x.1 < 0 := by unfold lor at hl; nlinarith [dot_nn x.2]
  have hneg := pt_of_lor (x := -x) (by simpa [lor] using hl) (neg_pos.mpr hx)
  have hxy := lor_time_bound (-x).2 y.2
  rw [hneg] at hxy
  simp only [lor, Prod.fst_neg, Prod.snd_neg, neg_dotProduct] at hxy hp
  linarith

namespace Frame

/-- To construct a frame from a linear map, it suffices to check isometry
and the time orientation at the origin. -/
def ofLinear (F : A →ₗ[ℝ] A)
    (h : ∀ u v, lor (F u) (F v) = lor u v)
    (h0 : 0 < (F (pt 0)).1) : Frame := by
  have hinj : Function.Injective F := by
    intro u v huv
    apply sub_eq_zero.mp
    apply lor_nondeg
    intro x
    rw [lor_sub_left, ← h u, ← h v, huv, sub_self]
  refine ⟨(LinearEquiv.ofInjectiveEndo F hinj).toContinuousLinearEquiv, h, ?_⟩
  intro x
  change 0 < (F (pt x)).1
  exact future_of_pair (by rw [h, lor_pt]) h0 (by rw [h, lor_pt])
    (by rw [h, lor_comm, lor_o, pt_fst]; exact neg_neg_of_pos (time_pos x))

/-- A version with unbundled linearity. -/
def mkMap (F : A → A)
    (ha : ∀ x y, F (x + y) = F x + F y)
    (hs : ∀ (r : ℝ) x, F (r • x) = r • F x)
    (h : ∀ u v, lor (F u) (F v) = lor u v)
    (h0 : 0 < (F (pt 0)).1) : Frame :=
  ofLinear {toFun := F, map_add' := ha, map_smul' := hs} h h0

end Frame

def boostDir (x : V) := pt 0 + pt x

theorem boostDir_sq (x : V) : lor (boostDir x) (boostDir x) = -2 * (1 + time x) := by
  rw [boostDir, lor_add, lor_add_left, lor_add_left, lor_pt, lor_pt,
    lor_comm (pt x) (pt 0), lor_o, pt_fst]
  ring

def boostMap (x : V) (v : A) : A :=
  (-lor (boostDir x) v / (1 + time x)) • boostDir x - v

theorem boostMap_origin (x : V) : boostMap x (pt 0) = pt x := by
  have hp : 1 + time x ≠ 0 := by linarith [time_pos x]
  have he : -lor (boostDir x) (pt 0) = 1 + time x := by
    rw [lor_comm, lor_o, neg_neg, boostDir, Prod.fst_add, pt_fst, pt_fst, time_zero]
  rw [boostMap, he, div_self hp, one_smul, boostDir, add_sub_cancel_left]

def boost (x : V) : Frame := Frame.mkMap (boostMap x)
  (by
    intro u v
    simp only [boostMap, lor_add, neg_add, add_div, add_smul]
    abel)
  (by
    intro r u
    rw [boostMap, boostMap, lor_smul, smul_sub, smul_smul, ← mul_neg, mul_div_assoc])
  (by
    intro u v
    simp only [boostMap, lor_sub_left, lor_smul_left, lor_sub, lor_smul, boostDir_sq]
    rw [lor_comm u (boostDir x)]
    have hp : 1 + time x ≠ 0 := by linarith [time_pos x]
    field_simp
    ring)
  (by rw [boostMap_origin, pt_fst]; exact time_pos x)

@[simp] theorem boost_apply (x : V) (v : A) : (boost x).L v = boostMap x v := rfl

@[simp] theorem boost_zero (x : V) : (boost x).act 0 = x :=
  congrArg Prod.snd (boostMap_origin x)

end Lengths.Hyp
