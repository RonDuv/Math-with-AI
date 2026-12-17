import OrderT.Arc

/-! A three-piece interpolation with fixed ends and one moving breakpoint image. -/

set_option autoImplicit false
noncomputable section
namespace OrderT.Arc

variable {a c b y x L δ : ℝ}

def tent (a c b y x : ℝ) : ℝ :=
  if x ≤ c then interp a c a y x
  else if x ≤ b then interp c b y b x else x

theorem tent_left (h : x ≤ c) : tent a c b y x = interp a c a y x := by
  rw [tent, ite_eq_left h]

theorem tent_mid (ha : a < c) (h : c ≤ x) (h' : x ≤ b) :
    tent a c b y x = interp c b y b x := by
  rcases h.eq_or_lt with rfl|hc
  · rw [tent_left le_rfl, interp_right ha, interp_left]
  · rw [tent, ite_eq_right hc.not_ge, ite_eq_left h']

theorem tent_right (h : c < b) (hx : b ≤ x) : tent a c b y x = x := by
  rcases hx.eq_or_lt with rfl|hb
  · rw [tent, ite_eq_right h.not_ge, ite_eq_left le_rfl, interp_right h]
  · rw [tent, ite_eq_right (h.trans hb).not_ge, ite_eq_right hb.not_ge]

theorem tent_period (ha : a < c) (hb : c < b) (hw : b ≤ a+1) :
    tent a c b y (a+1) = tent a c b y a + 1 := by
  rw [tent_right hb hw, tent_left ha.le, interp_left]

theorem tent_seg (ha : a < c) (hb : c < b) (hL : 1 ≤ L)
    (hy : Slope L (c-a) (y-a)) (hy' : Slope L (b-c) (b-y)) :
    OnSeg L a (a+1) (tent a c b y) := by
  have h1 : OnSeg L a c (tent a c b y) :=
    seg_congr (interp_seg ha hy) (fun _ _ hx => tent_left hx)
  have h2 : OnSeg L c b (tent a c b y) :=
    seg_congr (interp_seg hb hy') (fun _ hx hx' => tent_mid ha hx hx')
  have h3 : OnSeg L b (a+1) (tent a c b y) :=
    seg_congr (seg_id hL _ _) (fun _ hx _ => tent_right hb hx)
  exact (h1.join h2).join h3

theorem tent_id (ha : a < c) (hb : c < b) (x : ℝ) : tent a c b c x = x := by
  unfold tent
  split
  · exact interp_id ha _
  split
  · exact interp_id hb _
  rfl

theorem tent_dep {y' D : ℝ} (ha : a < c) (hb : c < b) (hy : |y-y'| ≤ D)
    (hx : a ≤ x) : |tent a c b y x - tent a c b y' x| ≤ D := by
  have hd : 0 ≤ D := (abs_nonneg _).trans hy
  rcases le_total x c with hc|hc
  · rw [tent_left hc, tent_left hc]
    exact interp_dep ha hx hc (by simpa using hd) hy
  rcases le_total x b with hb'|hb'
  · rw [tent_mid ha hc hb', tent_mid ha hc hb']
    exact interp_dep hb hc hb' hy (by simpa using hd)
  rw [tent_right hb hb', tent_right hb hb', sub_self, abs_zero]
  exact hd


theorem tent_bounds (ha : a < c) (hb : c < b) (hδ : 0 < δ) :
    ∃ L, 1 ≤ L ∧ ∀ y : ℝ, δ ≤ y-a → δ ≤ b-y → OnSeg L a (a+1) (tent a c b y) := by
  obtain ⟨M,hm,hm'⟩ := slopes_exist _ δ (b-a) (sub_pos.mpr ha) hδ
  obtain ⟨N,hn,hn'⟩ := slopes_exist _ δ (b-a) (sub_pos.mpr hb) hδ
  have hL := hm.trans (le_max_left M N)
  refine ⟨max M N,hL,?_⟩
  intro y hy hy'
  apply tent_seg ha hb hL
  · exact (hm' _ hy (by linarith)).weaken (le_max_left _ _) (by linarith)
      (sub_nonneg.mpr ha.le)
  · exact (hn' _ hy' (by linarith)).weaken (le_max_right _ _) (by linarith)
      (sub_nonneg.mpr hb.le)

def Varies (C : ℝ) (Y : Input → ℝ) : Prop :=
  ∀ X Z ε, 0 ≤ ε → Near X Z ε → |Y X - Y Z| ≤ C * ε

theorem tents {C : ℝ} (ha : a < c) (hb : c < b) (hw : b ≤ a+1)
    (Y : Input → ℝ) (hδ : 0 < δ) (hC : 1 ≤ C)
    (hY : ∀ X, δ ≤ Y X - a ∧ δ ≤ b - Y X) (hk : Varies C Y) :
    ∃ B : Input → Lift, Admissible B ∧ ∀ X, Supported (B X) a b ∧
      B X a = a ∧ B X c = Y X ∧ (Y X = c → B X = 1) := by
  obtain ⟨M,hm,hm'⟩ := tent_bounds ha hb hδ
  obtain ⟨B,hB,he⟩ := extended (fun X => tent a c b (Y X)) a M C hm hC
    (fun X => hm' _ (hY X).1 (hY X).2) (fun _ => tent_period ha hb hw)
    (fun X Z ε hε hnear t ht _ => tent_dep ha hb (hk X Z ε hε hnear) ht)
  refine ⟨B,hB,?_⟩
  intro X
  refine ⟨?_,?_,?_,?_⟩
  · intro t hl hr
    rw [he X t ((ha.trans hb).le.trans hl) hr, tent_right hb hl]
  · rw [he X a le_rfl ((ha.trans hb).le.trans hw), tent_left ha.le, interp_left]
  · rw [he X c ha.le (hb.le.trans hw), tent_left le_rfl, interp_right ha]
  · intro h
    apply Lift.eqOn_segment a
    intro t hl hr
    rw [he X t hl hr, h, tent_id ha hb, Lift.one_apply]

end OrderT.Arc

