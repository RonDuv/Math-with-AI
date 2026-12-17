import OutF3.Nielsen.Paths

/-!
Local confluence for descents from a fixed basis. The squares and pentagons
come from equations in both the actual automorphism group and the proposed
image. Only the lower vertices need to have unique path values at this stage.
-/

set_option autoImplicit false

namespace OutF3.Nielsen

variable {G : Type*} [Group G]

/-- Agreement of the values assigned at `f` by two choices of first move. -/
def Agree (s : S →* G) (e : Letter → Letter → G) (f : MulAut W) (x y u v : Letter) : Prop :=
  ∀ (g t : G), Val s e (f * E x y) (g * e x y) → Val s e (f * E u v) (t * e u v) → g = t

variable {s : S →* G} {e : Letter → Letter → G} {f : MulAut W}
  {x y u v z : Letter}

theorem Agree.symm (h : Agree s e f x y u v) : Agree s e f u v x y :=
  fun _ _ a b => (h _ _ b a).symm

theorem Agree.trans {a b : Letter} (h : Agree s e f x y u v) (k : Agree s e f u v a b) :
    Agree s e f x y a b := by
  intro g t vg vt
  obtain ⟨w, hw⟩ := Val.exists_val s e (f * E u v)
  have hw' : Val s e (f * E u v) (w * (e u v)⁻¹ * e u v) := by rwa [inv_mul_cancel_right]
  exact (h _ _ vg hw').trans (k _ _ hw' vt)

namespace UniqueBelow

variable (ih : UniqueBelow s e (height f)) (r : Relations s e)

include ih r

theorem square (d : Down f x y) (d' : Down f u v)
    (hc : Commute (E x y) (E u v)) (hc' : Commute (e x y) (e u v))
    (hl : height (f * E x y * E u v) < height f) : Agree s e f x y u v := by
  intro g t vg vt
  have h₁ := ih.edge r d.lt d'.valid vg
  have h₂ := ih.edge r d'.lt d.valid vt
  rw [mul_assoc, ← hc.eq, ← mul_assoc, mul_assoc t, ← hc'.eq, ← mul_assoc] at h₂
  exact mul_right_cancel (mul_right_cancel (ih hl h₁ h₂))

theorem pentagon {a b c j : Letter} (d : Down f x y) (d' : Down f u v)
    (hab : a.1 ≠ b.1) (hcj : c.1 ≠ j.1)
    (hc : E x y * E u v = E u v * E a b * E c j)
    (hc' : e x y * e u v = e u v * e a b * e c j)
    (hl : height (f * E x y * E u v) < height f)
    (hl' : height (f * E u v * E a b) < height f) : Agree s e f x y u v := by
  intro g t vg vt
  have h₁ := ih.edge r d.lt d'.valid vg
  have h₂ := ih.edge r hl' hcj (ih.edge r d'.lt hab vt)
  rw [mul_assoc f, mul_assoc f, ← hc, ← mul_assoc,
    mul_assoc t, mul_assoc t, ← hc', ← mul_assoc] at h₂
  exact mul_right_cancel (mul_right_cancel (ih hl h₁ h₂))

theorem independent (d : Down f x y) (d' : Down f u v)
    (hxu : x.1 ≠ u.1) (hxv : x.1 ≠ v.1) (huy : u.1 ≠ y.1) :
    Agree s e f x y u v :=
  ih.square r d d' (E_independent _ _ _ _ hxu hxv huy d.valid d'.valid)
    (r.independent _ _ _ _ hxu hxv huy d.valid d'.valid)
    ((d'.unchanged hxu.symm hxv.symm y).lt.trans d.lt)

theorem opposite (d : Down f x y) (d' : Down f (bar x) v) :
    Agree s e f x y (bar x) v := by
  have hxv : x.1 ≠ v.1 := d'.valid
  apply ih.square r d d' (E_opposite _ _ _ d.valid hxv) (r.opposite _ _ _ d.valid hxv)
  apply height_lt (x := x)
  · rw [entry_E_right _ hxv, entry_E_self _ d.valid, entry_E_other _ hxv.symm, mul_assoc]
    exact d.below.diff_lt d'.right_below
  · intro w hw
    rw [entry_E_other _ (show w.1 ≠ (bar x).1 from hw), entry_E_other _ hw]

theorem chain (d : Down f x y) (d' : Down f y z) : Agree s e f x y y z := by
  have hxz := Ne.symm ((wt_entry_iff _ _ _).not.mp (d'.below.lt.trans d.below.lt).ne)
  have d'' : Down f x z := ⟨hxz, d'.below.trans d.below⟩
  exact ih.pentagon r d d' hxz d.valid
    (E_chain _ _ _ d.valid hxz d'.valid) (r.chain _ _ _ d.valid hxz d'.valid)
    ((d'.unchanged d.valid.symm hxz.symm y).lt.trans d.lt)
    ((d''.unchanged d.valid d'.valid.symm z).lt.trans d'.lt)

theorem chainBar (d : Down f x y) (d' : Down f (bar y) z) :
    Agree s e f x y (bar y) z := by
  have hyz : y.1 ≠ z.1 := d'.valid
  have hz : wt (entry f z) < wt (entry f y) := by simpa using d'.below.lt
  have hxz := Ne.symm ((wt_entry_iff _ _ _).not.mp (hz.trans d.below.lt).ne)
  have d'' : Down (f * E (bar y) z) x y := by
    refine ⟨d.valid, ?_⟩
    rw [entry_E_right _ hyz, entry_E_other _ (show x.1 ≠ (bar y).1 from d.valid)]
    exact d'.right_below.trans d.below
  exact ih.pentagon r d d' d.valid (show x.1 ≠ (bar z).1 from hxz)
    (E_chainBar _ _ _ d.valid hxz hyz) (r.chainBar _ _ _ d.valid hxz hyz)
    ((d'.unchanged d.valid.symm hxz.symm y).lt.trans d.lt)
    (d''.lt.trans d'.lt)

theorem priority (d : Down f x y) (d' : Down f x z)
    (h : wt (entry f y) < wt (entry f z)) : Agree s e f x y x z := by
  have hzy := Ne.symm ((wt_entry_iff _ _ _).not.mp h.ne)
  have d'' : Down f z y := ⟨hzy, d.below.of_common d'.below h⟩
  exact (ih.independent r d d'' d'.valid d.valid hzy).trans (ih.chain r d' d'').symm

theorem same (d : Down f x y) (d' : Down f x z) : Agree s e f x y x z := by
  rcases lt_trichotomy (wt (entry f y)) (wt (entry f z)) with h | h | h
  · exact ih.priority r d d' h
  · rcases eq_or_eq_bar ((wt_entry_iff _ _ _).mp h) with he | he
    · subst z
      exact fun _ _ a b => mul_right_cancel (ih d.lt a b)
    · have hb := d.below
      rw [he, entry_bar] at hb
      exact False.elim (d'.below.not_inv hb)
  · exact (ih.priority r d' d h).symm

/-- All possible pairs of descents at one peak. -/
theorem peak (d : Down f x y) (d' : Down f u v) : Agree s e f x y u v := by
  rcases letter_cases_at u x with rfl | rfl | hux
  · exact ih.same r d d'
  · exact ih.opposite r d d'
  rcases letter_cases_at u y with rfl | rfl | huy
  · exact ih.chain r d d'
  · exact ih.chainBar r d d'
  rcases letter_cases_at x v with rfl | rfl | hxv
  · exact (ih.chain r d' d).symm
  · exact (ih.chainBar r d' d).symm
  · exact ih.independent r d d' hux.symm hxv huy

end UniqueBelow

end OutF3.Nielsen
