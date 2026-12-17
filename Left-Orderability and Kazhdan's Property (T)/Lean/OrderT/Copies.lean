import OrderT.Dyadic

/-! Transport a supported family to the first interval of the dyadic construction. -/

set_option autoImplicit false
noncomputable section
namespace OrderT.Loc
open OrderT.Dyadic

variable {a b s t L : ℝ} {f : Lift}

def chart (a b t : ℝ) := a + 4*(b-a)*(t-1/2)
def pull (a b : ℝ) (f : Lift) (t : ℝ) := 1/2 + (f (chart a b t) - a)/(4*(b-a))

theorem chart_left (a b : ℝ) : chart a b (1/2) = a := by simp [chart]
theorem chart_right (a b : ℝ) : chart a b (3/4) = b := by unfold chart; ring

theorem chart_sub (a b s t : ℝ) : chart a b t - chart a b s = 4*(b-a)*(t-s) := by
  unfold chart
  ring

theorem chart_pos (h : a < b) : 0 < 4*(b-a) := mul_pos (by norm_num) (sub_pos.mpr h)

theorem chart_strict (h : a < b) : StrictMono (chart a b) := by
  intro s t hst
  apply sub_pos.mp
  rw [chart_sub]
  exact mul_pos (chart_pos h) (sub_pos.mpr hst)

theorem chart_pull (h : a < b) (f : Lift) (t : ℝ) :
    chart a b (pull a b f t) = f (chart a b t) := by
  change a + 4*(b-a)*(1/2 + (f (chart a b t) - a)/(4*(b-a)) - 1/2) = _
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (chart_pos h).ne',add_sub_cancel]

theorem pull_left (h : a < b) (h' : b < a+1) (hf : Supported f a b) :
    pull a b f (1/2) = 1/2 := by
  have he := hf (a+1) h'.le le_rfl
  rw [Lift.add_one] at he
  apply (chart_strict h).injective
  rw [chart_pull h,chart_left]
  linarith

theorem pull_right (h : a < b) (h' : b < a+1) (hf : Supported f a b) :
    pull a b f (3/4) = 3/4 := by
  apply (chart_strict h).injective
  rw [chart_pull h,chart_right,hf b le_rfl h'.le]

theorem pull_seg (h : a < b) (hb : Bi L f) : OnSeg L (1/2) (3/4) (pull a b f) := by
  intro s t _ hst _
  have hp := hb.slope ((chart_strict h).monotone hst)
  rw [← chart_pull h,← chart_pull h,chart_sub,chart_sub] at hp
  constructor
  · apply (mul_le_mul_iff_right₀ (chart_pos h)).mp
    rw [mul_left_comm]
    exact hp.1
  · apply (mul_le_mul_iff_right₀ (chart_pos h)).mp
    rw [mul_left_comm]
    exact hp.2

theorem pull_dep (h : a < b) {C ε : ℝ} (he : 0 ≤ ε) {g : Lift}
    (hf : ∀ t, |f t - g t| ≤ C * ε) (t : ℝ) :
    |pull a b f t - pull a b g t| ≤ max 1 (C/(4*(b-a))) * ε := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀' (chart_pos h)).mpr
  have hs := hf (chart a b t)
  rw [← chart_pull h,← chart_pull h,chart_sub,abs_mul,abs_of_pos (chart_pos h)] at hs
  exact hs


/-- The three identities determine the copies on [0,1]. -/
structure Copied (a b : ℝ) (f P : Lift) : Prop where
  left : ∀ t, 0 ≤ t → t ≤ 1/2 → P t = t
  mid : ∀ t, 1/2 ≤ t → t ≤ 3/4 → chart a b (P t) = f (chart a b t)
  right : ∀ t, 1/2 ≤ t → t ≤ 1 → P (rise t) = rise (P t)

theorem makeCopies (h : a < b) (h' : b < a+1) {F : Input → Lift} (hf : Admissible F)
    (hs : ∀ X, Supported (F X) a b) : ∃ p : Recipe, ∀ X, Copied a b (F X) (p.val X) := by
  obtain ⟨L,C,hc,hb,hn⟩ := hf
  have hl : 1 ≤ L := (hb ⟨fun _ => 1,fun _ => ⟨Bi.ident.weaken (by norm_num),rfl⟩⟩).one
  obtain ⟨p,hp⟩ := Dyadic.recipe (fun X => pull a b (F X)) hl
    (le_max_left 1 (C/(4*(b-a)))) (fun X => pull_left h h' (hs X))
    (fun X => pull_right h h' (hs X)) (fun X => pull_seg h (hb X))
    (fun X Y ε he hxy t _ _ => pull_dep h he (hn X Y ε he hxy) t)
  refine ⟨p,fun X => ⟨(hp X).1,?_,(hp X).2.2⟩⟩
  intro t ht hu
  rw [(hp X).2.1 t ht hu,chart_pull h]

end OrderT.Loc

