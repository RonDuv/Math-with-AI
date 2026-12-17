import OutF3.Nielsen.Height

/-! Label a descending path backwards from its terminal signed permutation. -/

set_option autoImplicit false

namespace OutF3.Nielsen

variable {G : Type*} [Group G]

/-- Values attributed to automorphisms by some descending path. -/
inductive Val (s : S →* G) (e : Letter → Letter → G) : MulAut W → G → Prop where
  | terminal (p : S) : Val s e (signed p) (s p)
  | step {f : MulAut W} {x y : Letter} {g : G} (d : Down f x y)
      (tail : Val s e (f * E x y) (g * e x y)) : Val s e f g

namespace Val

variable {s : S →* G} {e : Letter → Letter → G}

theorem exists_val (s : S →* G) (e : Letter → Letter → G) (f : MulAut W) :
    ∃ g, Val s e f g := by
  induction f using descent_induction with
  | base p => exact ⟨_, terminal p⟩
  | step a x y d ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g * (e x y)⁻¹, Val.step d ?_⟩
    rwa [inv_mul_cancel_right]

theorem alternatives {f : MulAut W} {g : G} (h : Val s e f g) :
    (∃ p : S, f = signed p ∧ g = s p) ∨
      ∃ x y, Down f x y ∧ Val s e (f * E x y) (g * e x y) := by
  cases h with
  | terminal p => exact Or.inl ⟨p, rfl, rfl⟩
  | step d tail => exact Or.inr ⟨_, _, d, tail⟩

/-- Relabeling a whole descending path. This does not require uniqueness. -/
theorem relabel {f : MulAut W} {g : G} (h : Val s e f g) (r : Relations s e) (p : S) :
    Val s e (f * signed p) (g * s p) := by
  induction h with
  | terminal q =>
    rw [← map_mul, ← map_mul]
    exact terminal _
  | @step a x y b d _ ih =>
    have d' := d.relabel p
    apply Val.step d'
    rw [mul_assoc, E_equiv p _ _ d'.valid, mul_assoc b, r.equiv p _ _ d'.valid,
      act_apply_inv, act_apply_inv, ← mul_assoc, ← mul_assoc]
    exact ih

end Val

/-- Uniqueness of the path value at heights strictly below `n`. -/
def UniqueBelow (s : S →* G) (e : Letter → Letter → G) (n : ℕ) : Prop :=
  ∀ {f : MulAut W} {g t : G}, height f < n → Val s e f g → Val s e f t → g = t

namespace UniqueBelow

variable {s : S →* G} {e : Letter → Letter → G} {n : ℕ}
  {f : MulAut W} {g : G} {x y : Letter}

theorem down (ih : UniqueBelow s e n) (h : height f < n) (d : Down f x y)
    (v : Val s e f g) : Val s e (f * E x y) (g * e x y) := by
  obtain ⟨t, ht⟩ := Val.exists_val s e (f * E x y)
  have h' : Val s e f (t * (e x y)⁻¹) := Val.step d (by rwa [inv_mul_cancel_right])
  rwa [ih h v h', inv_mul_cancel_right]

theorem up (r : Relations s e) (h : x.1 ≠ y.1) (d : Down (f * E x y) x (bar y))
    (v : Val s e f g) : Val s e (f * E x y) (g * e x y) := by
  apply Val.step d
  rwa [E_inv, r.inv x y h, mul_inv_cancel_right, mul_inv_cancel_right]

/-- When the multiplier is largest, the two ends of the edge both descend
to the same basis up to a signed rotation. -/
theorem triangle (ih : UniqueBelow s e n) (r : Relations s e)
    (h : height f < n) (hxy : x.1 ≠ y.1)
    (d : Down f y x) (d' : Down (f * E x y) (bar y) x)
    (v : Val s e f g) : Val s e (f * E x y) (g * e x y) := by
  apply Val.step d'
  rw [mul_assoc, E_rotate _ _ hxy, mul_assoc g, r.rotate _ _ hxy, ← mul_assoc, ← mul_assoc]
  exact (ih.down h d v).relabel r _

/-- Uniqueness at the source suffices to transport a value across every
elementary edge, even if it is descent in neither direction. -/
theorem edge (ih : UniqueBelow s e n) (r : Relations s e)
    (h : height f < n) (hxy : x.1 ≠ y.1)
    (v : Val s e f g) : Val s e (f * E x y) (g * e x y) := by
  have h₁ : wt (entry f x) ≠ wt (entry f y) := (wt_entry_iff f _ _).not.mpr hxy
  have h₂ : wt (entry (f * E x y) x) ≠ wt (entry f y) := by
    rw [← entry_E_other f hxy.symm y]
    exact (wt_entry_iff _ _ _).not.mpr hxy
  have h₃ := wt_entry_changed f hxy
  by_cases ha : wt (entry f y) < wt (entry f x) ∧
      wt (entry (f * E x y) x) < wt (entry f x)
  · exact ih.down h ⟨hxy, ha.1, by rw [← entry_E_self _ hxy]; exact ha.2⟩ v
  by_cases hb : wt (entry f y) < wt (entry (f * E x y) x) ∧
      wt (entry f x) < wt (entry (f * E x y) x)
  · apply up r hxy _ v
    refine ⟨hxy, ?_, ?_⟩
    · rw [entry_bar, wt_inv, entry_E_other _ hxy.symm]
      exact hb.1
    · rw [← entry_E_self _ (show x.1 ≠ (bar y).1 from hxy), E_inv, mul_inv_cancel_right]
      exact hb.2
  have h₄ : wt (entry f x) < wt (entry f y) := by omega
  have h₅ : wt (entry (f * E x y) x) < wt (entry f y) := by omega
  apply ih.triangle r h hxy _ _ v
  · refine ⟨hxy.symm, h₄, ?_⟩
    rw [← wt_inv, mul_inv_rev, inv_inv, ← entry_E_self _ hxy]
    exact h₅
  · refine ⟨hxy.symm, ?_, ?_⟩
    · rw [entry_bar, wt_inv, entry_E_other _ hxy.symm]
      exact h₅
    · rw [entry_bar, entry_E_other _ hxy.symm, entry_E_self _ hxy, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel, mul_one, wt_inv, wt_inv]
      exact h₄

end UniqueBelow

end OutF3.Nielsen
