import Lengths.TriangleDevelop

/-!
# Disjoint support regions in the common hyperboloid

The three side lines admit explicit separating functions. This gives disjoint
open regions containing the complete lines, without any limit at infinity.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Real Set Filter Topology
namespace Lengths.Hyp.Triangle

def sideAxis (i : Fin 3) (s : ℝ) := (side i).act (cyl s 0 0)

theorem time_axis (i : Fin 3) (s : ℝ) : time (sideAxis i s) = 2 * q * cosh s := by
  rw [sideAxis, side_act, time_E]
  change (pt (C.act _)).1 = _
  rw [Frame.pt_act, C_L]
  simp only [sideMap, pt_fst, pt_snd, time_cyl, rad_zero, cyl_1]
  ring

theorem axis_z₀ (i : Fin 3) (s : ℝ) :
    zCoord i (sideAxis i s) = q * (cosh s - 3 * sinh s) / 2 := by
  rw [zCoord, sideAxis, side_in, Frame.act, C_L]
  simp [sideMap, time_cyl]

theorem axis_z₁ (i : Fin 3) (s : ℝ) :
    zCoord (i + 1) (sideAxis i s) = q * (cosh s + 3 * sinh s) / 2 := by
  rw [zCoord, sideAxis, side_out]
  change (rot.symm.L (pt (C.act _))).2 0 = _
  rw [Frame.pt_act, rot_symm_C_L]
  simp [time_cyl]

theorem zCoord_cycle (i : Fin 3) (x : V) :
    zCoord i x + zCoord (i + 1) x + zCoord (i + 2) x = 0 := by
  have he := zCoord_sum x
  have hc : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc i with rfl | rfl | rfl
  · exact he
  · change zCoord 1 x + zCoord 2 x + zCoord 0 x = 0
    linarith
  · change zCoord 2 x + zCoord 0 x + zCoord 1 x = 0
    linarith

theorem axis_z₂ (i : Fin 3) (s : ℝ) :
    zCoord (i + 2) (sideAxis i s) = -q * cosh s := by
  have h := zCoord_cycle i (sideAxis i s)
  rw [axis_z₀, axis_z₁] at h
  linarith

def separator (i : Fin 3) (x : V) := time x + 2 * zCoord (i + 2) x

theorem separator_cont (i : Fin 3) : Continuous (separator i) := by
  have hz : Continuous (zCoord (i + 2)) :=
    (continuous_apply 0).comp ((E (i + 2)).symm.diff.continuous)
  exact (smooth_time (n := ∞)).continuous.add (continuous_const.mul hz)

theorem separator_self (i : Fin 3) (s : ℝ) : separator i (sideAxis i s) = 0 := by
  rw [separator, time_axis, axis_z₂]
  ring

theorem other_index {i j : Fin 3} (h : i ≠ j) : j = i + 1 ∨ j = i + 2 := by
  have h' : ∀ k l : Fin 3, k ≠ l → l = k + 1 ∨ l = k + 2 := by decide
  exact h' i j h

theorem separator_other {i j : Fin 3} (h : i ≠ j) (s : ℝ) :
    0 < separator j (sideAxis i s) := by
  rw [separator, time_axis]
  rcases other_index h with rfl | rfl
  · have h₀ : ∀ k : Fin 3, k + 1 + 2 = k := by decide
    rw [h₀, axis_z₀]
    have hpos := mul_pos q_pos (exp_pos (-s))
    rw [← cosh_sub_sinh] at hpos
    linarith
  · have h₁ : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
    rw [h₁, axis_z₁]
    have hpos := mul_pos q_pos (exp_pos s)
    rw [← cosh_add_sinh] at hpos
    linarith

def zone (i : Fin 3) : Set V :=
  {x | ∀ j, i ≠ j → |separator i x| < |separator j x|}

def below (t : ℝ) : Set V := {x | ∀ j, τ j x < t}

/-- The support region for the central correction, in global coordinates. -/
def core (i : Fin 3) (T : ℝ) : Set V := zone i ∩ below (T - 1 / 10)

/-- The corresponding region in the local coordinates of the side. -/
def coreLocal (i : Fin 3) (T : ℝ) : Set V := (side i).act ⁻¹' core i T

theorem zone_open (i : Fin 3) : IsOpen (zone i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ j, i ≠ j → |separator i y| < |separator j y|
  apply eventually_all.mpr
  intro j
  by_cases h : i ≠ j
  · have he := (isOpen_lt (separator_cont i).abs (separator_cont j).abs).eventually_mem
      (x := x) (hx j h)
    filter_upwards [he] with y hy _
    exact hy
  · exact Eventually.of_forall fun _ h' => False.elim (h h')

theorem axis_mem_zone (i : Fin 3) (s : ℝ) : sideAxis i s ∈ zone i := by
  intro j h
  rw [separator_self, abs_zero]
  exact abs_pos.mpr (separator_other h s).ne'

theorem zone_avoids {i j : Fin 3} {x : V} (h : i ≠ j) (hx : x ∈ zone i) :
    x ∉ zone j := fun hy => (hx j h).not_ge (hy i h.symm).le

theorem below_open (t : ℝ) : IsOpen (below t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ j, τ j y < t
  exact eventually_all.mpr fun j => ((τ_cont j).tendsto x).eventually (eventually_lt_nhds (hx j))

theorem core_open (i : Fin 3) (T : ℝ) : IsOpen (core i T) :=
  (zone_open i).inter (below_open _)

theorem coreLocal_open (i : Fin 3) (T : ℝ) : IsOpen (coreLocal i T) :=
  (core_open i T).preimage (side i).diff.continuous

theorem core_disjoint {i j : Fin 3} {T : ℝ} (h : i ≠ j) : Disjoint (core i T) (core j T) :=
  Set.disjoint_left.mpr fun _ hi hj => zone_avoids h hi.1 hj.1

theorem height_lt {x : V} {b : ℝ} (hb : 2 * time x ≤ exp b) : x ∈ below b := by
  intro j
  let p := (E j).symm.act x
  have hr : 1 ≤ rad (p 1) (p 2) := by
    unfold rad
    apply Real.one_le_sqrt.mpr
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  have hsub : 0 < time p - p 0 := by
    have hp := time_prod p
    have hh : 0 < (time p + p 0) * (time p - p 0) := by
      rw [hp]
      exact pow_pos (rad_pos _ _) _
    exact pos_of_mul_pos_right hh (time_plus_pos p).le
  have he : time p = time x := time_E_symm j _
  change log ((time p + p 0) / rad (p 1) (p 2)) < b
  rw [Real.log_lt_iff_lt_exp (div_pos (time_plus_pos p) (rad_pos _ _))]
  exact lt_of_le_of_lt (div_le_self (time_plus_pos p).le hr) (by linarith)

theorem log_two_lt : log 2 < 9 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2),
    show (9 : ℝ) / 10 = 9 / 20 + 9 / 20 by norm_num, exp_add]
  nlinarith [add_one_le_exp (9 / 20)]

theorem axis_below (i : Fin 3) (s : ℝ) : sideAxis i s ∈ below (|s| + a + log 2) := by
  apply height_lt
  rw [time_axis, exp_add, exp_log (by norm_num : (0 : ℝ) < 2), exp_add, exp_a]
  have hs := mul_nonneg q_pos.le (sinh_nonneg_iff.mpr (abs_nonneg s))
  rw [← cosh_add_sinh, cosh_abs]
  linarith

theorem axis_core {L : ℝ} (i : Fin 3) (s : ℝ) (hs : |s| ≤ L - 1) :
    sideAxis i s ∈ core i (L + a) := by
  refine ⟨axis_mem_zone i s, fun j => ?_⟩
  have h : τ j (sideAxis i s) < |s| + a + log 2 := axis_below i s j
  linarith [log_two_lt]

theorem axis_coreLocal {L : ℝ} (i : Fin 3) (s : ℝ) (hs : |s| ≤ L - 1) :
    cyl s 0 0 ∈ coreLocal i (L + a) := axis_core i s hs

theorem axis_safe {L : ℝ} (i : Fin 3) (s : ℝ) (hs : |s| ≤ L) :
    sideAxis i s ∈ zone i ∩ below (L + a + 1) := by
  refine ⟨axis_mem_zone i s, fun j => ?_⟩
  have h : τ j (sideAxis i s) < |s| + a + log 2 := axis_below i s j
  linarith [log_two_lt]

def seamFrame (D : ℝ) (i : Fin 3) : Frame := (E i).comp (shift D)

def seamLocal (A : ℝ) : Set V := {x | |tau x| < A - 1 / 2}

def seam (D A : ℝ) (i : Fin 3) : Set V := {x | |τ i x - D| < A - 1 / 2}

theorem seamFrame_act (D : ℝ) (i : Fin 3) (x : V) :
    (seamFrame D i).act x = (E i).act ((shift D).act x) := congrFun (Frame.comp_act _ _) _

theorem tau_shift (D : ℝ) (x : V) : tau ((shift D).act x) = D + tau x := by
  conv_lhs => rw [← cyl_tau x, shift_cyl, tau_cyl]

theorem tau_swap (x : V) : tau (swap.act x) = -tau x := by
  conv_lhs => rw [← cyl_tau x, swap_cyl, tau_cyl]

theorem τ_seamFrame (D : ℝ) (i : Fin 3) (x : V) :
    τ i ((seamFrame D i).act x) = D + tau x := by
  rw [seamFrame_act, τ_E, tau_shift]

theorem R_seamFrame (D : ℝ) (i : Fin 3) (x : V) :
    (R D i).act ((seamFrame D i).act x) = (seamFrame D i).act (swap.act x) := by
  rw [seamFrame_act, R_local, seamFrame_act]
  conv_lhs => rw [← cyl_tau x, shift_cyl, face_cyl]
  conv_rhs => rw [← cyl_tau x, swap_cyl, shift_cyl]
  rw [show 2 * D - (D + tau x) = D + -tau x by ring]

theorem seamLocal_open (A : ℝ) : IsOpen (seamLocal A) :=
  isOpen_lt (smooth_tau (n := ∞)).continuous.abs continuous_const

theorem seam_open (D A : ℝ) (i : Fin 3) : IsOpen (seam D A i) :=
  isOpen_lt ((τ_cont i).sub continuous_const).abs continuous_const

theorem axis_seamLocal {A : ℝ} (s : ℝ) (hs : |s| ≤ A - 1) :
    cyl s 0 0 ∈ seamLocal A := by
  change |tau (cyl s 0 0)| < A - 1 / 2
  rw [tau_cyl]
  linarith

theorem swap_mem_seamLocal {A : ℝ} {x : V} : swap.act x ∈ seamLocal A ↔ x ∈ seamLocal A := by
  simp only [seamLocal, mem_ofPred_eq, tau_swap, abs_neg]

theorem seamFrame_mem {D A : ℝ} {i : Fin 3} {x : V} :
    (seamFrame D i).act x ∈ seam D A i ↔ x ∈ seamLocal A := by
  simp only [seam, mem_ofPred_eq, τ_seamFrame, add_sub_cancel_left, seamLocal]

theorem seamLocal_symm {D A : ℝ} {i : Fin 3} {x : V} :
    (seamFrame D i).symm.act x ∈ seamLocal A ↔ x ∈ seam D A i := by
  rw [← seamFrame_mem (D := D) (i := i), Frame.act_symm_act]

theorem coreLocal_symm {T : ℝ} {i : Fin 3} {x : V} :
    (side i).symm.act x ∈ coreLocal i T ↔ x ∈ core i T := by
  rw [coreLocal, mem_preimage, Frame.act_symm_act]

theorem seam_high {D A : ℝ} {i : Fin 3} {x : V} (hD : A + 1 < D) (hx : x ∈ seam D A i) :
    1 < τ i x := by
  change |τ i x - D| < A - 1 / 2 at hx
  linarith [(abs_lt.mp hx).1]

theorem seam_disjoint {D A : ℝ} {i j : Fin 3} (hD : A + 1 < D) (h : i ≠ j) :
    Disjoint (seam D A i) (seam D A j) :=
  Set.disjoint_left.mpr fun x hi hj =>
    h (heights_separated i j x (seam_high hD hi) (seam_high hD hj))

theorem below_avoids_seam {D A T : ℝ} {x : V} (hD : T + A + 2 < D)
    (hx : x ∈ below (T + 1)) (i : Fin 3) : x ∉ seam D A i := by
  intro he
  change |τ i x - D| < A - 1 / 2 at he
  linarith [hx i, (abs_lt.mp he).1]

theorem core_seam_disjoint {D A T : ℝ} (hD : T + A + 2 < D) (i j : Fin 3) :
    Disjoint (core i T) (seam D A j) := by
  apply Set.disjoint_left.mpr
  intro x hx
  exact below_avoids_seam hD (fun k => (hx.2 k).trans (by linarith)) j

theorem high_avoids_core {T : ℝ} {x : V} {i : Fin 3}
    (hi : T - 1 / 10 ≤ τ i x) (j : Fin 3) : x ∉ core j T :=
  fun hx => hi.not_gt (hx.2 i)

theorem high_avoids_other_seam {D A : ℝ} {x : V} {i : Fin 3}
    (hD : A + 1 < D) (hi : 1 < τ i x) {j : Fin 3} (h : i ≠ j) : x ∉ seam D A j :=
  fun hx => h (heights_separated i j x hi (seam_high hD hx))

theorem high_below {D : ℝ} {x : V} {i : Fin 3} (hi : 1 < τ i x) (hu : τ i x < D) :
    x ∈ below D := by
  intro j
  rcases eq_or_ne i j with rfl | h
  · exact hu
  · exact (other_height_le _ _ _ h hi).trans_lt (hi.trans hu)

end Lengths.Hyp.Triangle
