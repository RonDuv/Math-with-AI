import OutF3.Nielsen.Basis
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Descent is well-founded and equivariant under signed permutations. -/

set_option autoImplicit false

namespace OutF3.Nielsen

def height (f : MulAut W) : ℕ := ∑ x : Letter, wt (entry f x)

@[simp] theorem height_signed (f : MulAut W) (p : S) :
    height (f * signed p) = height f := by
  simp only [height, entry_signed]
  exact Equiv.sum_comp p.1 (fun x => wt (entry f x))

theorem height_lt {f g : MulAut W} {x : Letter}
    (hx : wt (entry g x) < wt (entry f x))
    (ho : ∀ u : Letter, u.1 ≠ x.1 → entry g u = entry f u) :
    height g < height f := by
  apply Finset.sum_lt_sum _ ⟨x, Finset.mem_univ x, hx⟩
  intro u _
  rcases letter_cases_at u x with rfl | rfl | h
  · exact hx.le
  · simpa only [entry_bar, wt_inv] using hx.le
  · exact (congrArg wt (ho u h)).le

theorem height_lt_E {f : MulAut W} {x y : Letter} (h : x.1 ≠ y.1)
    (h' : wt ((entry f y)⁻¹ * entry f x) < wt (entry f x)) :
    height (f * E x y) < height f :=
  height_lt (x := x) (by rw [entry_E_self _ h]; exact h') (fun _ hu => entry_E_other f hu y)

namespace Down

variable {f : MulAut W} {x y : Letter}

theorem lt (d : Down f x y) : height (f * E x y) < height f := height_lt_E d.valid d.below.diff

theorem relabel (d : Down f x y) (p : S) :
    Down (f * signed p) ((p⁻¹ : S).1 x) ((p⁻¹ : S).1 y) :=
  ⟨(act_fst_iff p⁻¹ x y).not.mpr d.valid, by simpa using d.below⟩

theorem right_below (d : Down f (bar x) y) : Below (entry f x * entry f y) (entry f x) := by
  have h := d.below
  rw [entry_bar] at h
  constructor
  · rw [← wt_inv (entry f x * entry f y), mul_inv_rev]
    simpa only [wt_inv] using h.diff
  · rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, wt_inv]
    simpa only [wt_inv] using h.lt

theorem unchanged (d : Down f x y) {u : Letter} (hx : x.1 ≠ u.1) (hy : y.1 ≠ u.1)
    (v : Letter) : Down (f * E u v) x y :=
  ⟨d.valid, by rw [entry_E_other _ hx, entry_E_other _ hy]; exact d.below⟩

end Down

@[elab_as_elim]
theorem height_induction {P : MulAut W → Prop} (f : MulAut W)
    (step : ∀ a, (∀ b, height b < height a → P b) → P a) : P f := by
  induction f using (measure height).wf.induction with
  | h a ih => exact step a ih

@[elab_as_elim]
theorem descent_induction {P : MulAut W → Prop} (f : MulAut W)
    (base : ∀ p : S, P (signed p))
    (step : ∀ a x y, Down a x y → P (a * E x y) → P a) : P f := by
  induction f using height_induction with
  | step a ih =>
    by_cases ht : Terminal a
    · obtain ⟨p, rfl⟩ := ht.signed_basis
      exact base p
    · unfold Terminal at ht
      push Not at ht
      obtain ⟨x, y, d⟩ := ht
      exact step a x y d (ih _ d.lt)

end OutF3.Nielsen
