import OutF3.Nielsen.Generation
import OutF3.Nielsen.Peaks

/-!
The Nielsen presentation for the actual rank-three free group automorphisms.
Every assignment satisfying `Relations` extends uniquely to a homomorphism.
The extension is evaluation along descending paths. Uniqueness at each height
is proved by resolving pairs of first moves at strictly smaller heights.
-/

set_option autoImplicit false

namespace OutF3.Nielsen

variable {G : Type*} [Group G] {s : S →* G} {e : Letter → Letter → G}

namespace Relations

theorem val_unique (r : Relations s e) (f : MulAut W) :
    ∀ g t, Val s e f g → Val s e f t → g = t := by
  induction f using height_induction with
  | step a ih =>
    have ih' : UniqueBelow s e (height a) := by
      intro b g t h
      exact ih b h g t
    intro g t vg vt
    rcases vg.alternatives with ⟨p, rfl, rfl⟩ | ⟨x, y, d, v⟩
    · rcases vt.alternatives with ⟨q, he, rfl⟩ | ⟨x, y, d, _⟩
      · exact congrArg s (signed_injective he)
      · exact False.elim (terminal_signed p x y d)
    · rcases vt.alternatives with ⟨p, rfl, rfl⟩ | ⟨u, w, d', v'⟩
      · exact False.elim (terminal_signed p x y d)
      · exact ih'.peak r d d' _ _ v v'

private noncomputable def evaluate (s : S →* G) (e : Letter → Letter → G) (f : MulAut W) :=
  Classical.choose (Val.exists_val s e f)

private theorem spec (s : S →* G) (e : Letter → Letter → G) (f : MulAut W) :
    Val s e f (evaluate s e f) := Classical.choose_spec (Val.exists_val s e f)

private theorem eval_signed (r : Relations s e) (f : MulAut W) (p : S) :
    evaluate s e (f * signed p) = evaluate s e f * s p :=
  r.val_unique _ _ _ (spec _ _ _) ((spec _ _ _).relabel r _)

private theorem eval_edge (r : Relations s e) (f : MulAut W) {x y : Letter}
    (h : x.1 ≠ y.1) : evaluate s e (f * E x y) = evaluate s e f * e x y := by
  have ih : UniqueBelow s e (height f + 1) := by
    intro a g t _
    exact r.val_unique a g t
  exact r.val_unique _ _ _ (spec _ _ _) (ih.edge r (Nat.lt_succ_self _) h (spec _ _ _))

private theorem eval_one (r : Relations s e) : evaluate s e 1 = 1 := by
  apply r.val_unique _ _ _ (spec _ _ _)
  simpa using (Val.terminal (s := s) (e := e) 1)

private theorem eval_mul (r : Relations s e) (a b : MulAut W) :
    evaluate s e (a * b) = evaluate s e a * evaluate s e b := by
  induction b using induction_on with
  | one => rw [mul_one, r.eval_one, mul_one]
  | step f x y h ih => rw [← mul_assoc, r.eval_edge _ h, r.eval_edge _ h, ih, mul_assoc]
  | flip f ih => rw [← mul_assoc, r.eval_signed, r.eval_signed f, ih, mul_assoc]

/-- Extend a solution of the finite presentation to a homomorphism from the
actual group of free-group automorphisms. -/
noncomputable def extend (r : Relations s e) : MulAut W →* G where
  toFun := evaluate s e
  map_one' := r.eval_one
  map_mul' := r.eval_mul

@[simp] theorem extend_signed (r : Relations s e) (p : S) : r.extend (signed p) = s p :=
  r.val_unique _ _ _ (spec _ _ _) (.terminal p)

@[simp] theorem extend_E (r : Relations s e) (x y : Letter) (h : x.1 ≠ y.1) :
    r.extend (E x y) = e x y := by
  change evaluate s e (E x y) = _
  simpa only [one_mul, r.eval_one] using r.eval_edge 1 h

theorem extend_unique (r : Relations s e) (m : MulAut W →* G)
    (hE : ∀ x y, x.1 ≠ y.1 → m (E x y) = e x y)
    (hD : m (signed (flipAt 2)) = s (flipAt 2)) : m = r.extend := by
  ext f
  induction f using induction_on with
  | one => rw [map_one, map_one]
  | step a x y h ih => rw [map_mul, map_mul, ih, hE _ _ h, r.extend_E _ _ h]
  | flip a ih => rw [map_mul, map_mul, ih, hD, r.extend_signed]

end Relations

end OutF3.Nielsen
