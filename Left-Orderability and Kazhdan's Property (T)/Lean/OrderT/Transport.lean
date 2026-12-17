import OrderT.Copies
import OrderT.Tent

/-! Two fixed lifts for an interval. One moves the copies, the other
transports the initial copy to a prescribed support arc. -/
set_option autoImplicit false

noncomputable section
namespace OrderT.Loc
open OrderT.Dyadic Arc

variable {x l a b u v s t : ℝ}

theorem affine_le (x : ℝ) (hl : 0 < l) (h : s ≤ t) : x+l*s ≤ x+l*t :=
  add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h hl.le)

structure Stretches (x l : ℝ) (k : Lift) : Prop where
  fixed : Supported k x (x+l)
  start : k x = x
  half : ∀ t, 1/2 ≤ t → t ≤ 1 → k (x+l*t) = x+l*rise t

theorem make_stretch (x : ℝ) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ k : Lift, (∃ L, Bi L k) ∧ Stretches x l k := by
  let m := x+l*(1/2)
  let n := x+l*(3/4)
  have hm : x < m := by dsimp [m]; linarith
  have hm' : m < x+l := by dsimp [m]; linarith
  have hw : x+l ≤ x+1 := by linarith
  obtain ⟨L,hL,h⟩ := tent_bounds hm hm' (show 0 < l/4 by linarith)
  have hs := h n (by dsimp [n]; linarith) (by dsimp [n]; linarith)
  let k := extend x (tent x m (x+l) n) hL hs (tent_period hm hm' hw)
  have he (t : ℝ) (ht : x ≤ t) (hu : t ≤ x+1) : k t = tent x m (x+l) n t :=
    extend_eq ht hu
  refine ⟨k,⟨L,extend_bi⟩,⟨?_,?_,?_⟩⟩
  · intro t ht hu
    rw [he _ ((hm.trans hm').le.trans ht) hu,tent_right hm' ht]
  · rw [he _ le_rfl (by linarith),tent_left hm.le,interp_left]
  · intro t ht hu
    have ht' : m ≤ x+l*t := affine_le x hl ht
    have hu' : x+l*t ≤ x+l := by simpa using affine_le x hl hu
    have e : (x+l*t-m)/(x+l-m) = 2*t-1 := by
      apply (div_eq_iff (sub_pos.mpr hm').ne').mpr
      dsimp [m]
      ring
    rw [he _ (hm.le.trans ht') (hu'.trans hw),tent_mid hm ht' hu',interp,e]
    dsimp [n,rise]
    ring

theorem stretch_arc (hu : u < v) (hv : v < u+1) (ha : a < b) (hb : b < a+1) :
    ∃ c : Lift, (∃ L, Bi L c) ∧ ∀ t, u ≤ t → t ≤ v → c t = interp u v a b t := by
  let F (t : ℝ) := if t ≤ v then interp u v a b t else interp v (u+1) b (a+1) t
  have hleft (t : ℝ) (ht : t ≤ v) : F t = interp u v a b t := ite_eq_left ht
  have hright (t : ℝ) (ht : v ≤ t) : F t = interp v (u+1) b (a+1) t := by
    rcases ht.eq_or_lt with rfl|he
    · rw [hleft _ le_rfl,interp_right hu,interp_left]
    · exact ite_eq_right he.not_ge
  have hp : F (u+1) = F u + 1 := by
    rw [hright _ hv.le,hleft _ hu.le,interp_right hv,interp_left]
  obtain ⟨M,hm,hm'⟩ := slopes_exist _ _ (b-a) (sub_pos.mpr hu) (sub_pos.mpr ha)
  obtain ⟨N,hn,hn'⟩ := slopes_exist _ _ (a+1-b) (sub_pos.mpr hv) (sub_pos.mpr hb)
  have h₁ := (hm' _ le_rfl le_rfl).weaken (le_max_left M N) (by linarith)
    (sub_nonneg.mpr hu.le)
  have h₂ := (hn' _ le_rfl le_rfl).weaken (le_max_right M N) (by linarith)
    (sub_nonneg.mpr hv.le)
  have hs : OnSeg (max M N) u (u+1) F :=
    (seg_congr (interp_seg hu h₁) (fun t _ ht => hleft t ht)).join
      (seg_congr (interp_seg hv h₂) (fun t ht _ => hright t ht))
  have hl := hm.trans (le_max_left M N)
  refine ⟨extend u F hl hs hp,⟨_,extend_bi⟩,?_⟩
  intro t ht ht'
  rw [extend_eq ht (ht'.trans hv.le),hleft t ht']

def Carries (x l a b : ℝ) (c : Lift) : Prop :=
  ∀ t, 1/2 ≤ t → t ≤ 3/4 → c (x+l*t) = chart a b t

theorem make_carrier (x : ℝ) (hl : 0 < l) (hl' : l ≤ 1) (ha : a < b) (hb : b < a+1) :
    ∃ c : Lift, (∃ L, Bi L c) ∧ Carries x l a b c := by
  let u := x+l*(1/2)
  let v := x+l*(3/4)
  have hu : u < v := by dsimp [u,v]; linarith
  have hv : v < u+1 := by dsimp [u,v]; linarith
  obtain ⟨c,hc,he⟩ := stretch_arc hu hv ha hb
  refine ⟨c,hc,?_⟩
  intro t ht ht'
  have e : (x+l*t-u)/(v-u) = 4*(t-1/2) := by
    apply (div_eq_iff (sub_pos.mpr hu).ne').mpr
    dsimp [u,v]
    ring
  rw [he _ (affine_le x hl ht) (affine_le x hl ht'),interp,e,chart]
  ring

end OrderT.Loc

