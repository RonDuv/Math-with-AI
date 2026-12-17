import OutF3.CubeLift.Words
import OutF3.Nielsen.Moves

/-!
Checking the eight entries uses free reduction on a finite list of moves.
All decisions below are by reduction in the Lean kernel.
-/

set_option autoImplicit false

namespace OutF3.CubeLift

private def cross (v : Tuple) (s : Cube.Strand) : Tuple :=
  if s.2 then pos s.1 v else neg s.1 v

private theorem good_cross {v : Tuple} (hv : Good v) (s : Cube.Strand) : Good (cross v s) := by
  unfold cross
  split
  · exact hv.pos _
  · exact hv.neg _

private theorem strand_mk (s : Cube.Strand) (v : Tuple) (hv : Good v) :
    strand s (mk v hv) = mk (cross v s) (good_cross hv s) := by
  rcases s with ⟨i,b⟩
  cases b <;> rfl

private def run (w : Cube.Word) (v : Tuple) : Tuple := w.foldl cross v

private theorem run_good (w : Cube.Word) (v : Tuple) (hv : Good v) : Good (run w v) := by
  induction w generalizing v with
  | nil => exact hv
  | cons s w ih => exact ih _ (good_cross hv s)

private theorem applyWord_mk (w : Cube.Word) (v : Tuple) (hv : Good v) :
    applyWord w (mk v hv) = mk (run w v) (run_good w v hv) := by
  induction w generalizing v with
  | nil => rfl
  | cons s w ih =>
    rw [applyWord_cons, Equiv.Perm.mul_apply, strand_mk]
    exact ih _ (good_cross hv s)

/-- The left adjustment is either the multiplier or the identity. -/
private def adjL (x y : Nielsen.Letter) : F :=
  if x.1 ≠ y.1 ∧ x.2 = true ∧ (x.1 = 2 ∨ (x.1 = 1 ∧ y.1 = 2)) then Nielsen.gen y else 1

/-- The right adjustment is either the inverse multiplier or the identity. -/
private def adjR (x y : Nielsen.Letter) : F :=
  if x.1 ≠ y.1 ∧ x.2 = true ∧ (x.1 = 0 ∨ (x.1 = 1 ∧ y.1 = 0)) then (Nielsen.gen y)⁻¹ else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem entry_check :
    ∀ (x y : Nielsen.Letter) i,
      run (Cube.move x y) cubeTuple i = adjL x y * Nielsen.E x y (cubeTuple i) * adjR x y := by
  decide +kernel

theorem move_T (x y : Nielsen.Letter) :
    applyWord (Cube.move x y) T = act (Nielsen.E x y) T := by
  unfold T
  rw [applyWord_mk, act_mk, eq_comm, mk_eq]
  exact ⟨adjL x y, adjR x y, .inl (entry_check x y)⟩

private theorem rev_entry :
    ∀ i, flip cubeTuple i =
      FreeGroup.of (2 : Fin 3) * Nielsen.signed (Nielsen.flipAt 2) (cubeTuple i) * 1 := by
  decide +kernel

theorem rev_T : rev T = act (Nielsen.signed (Nielsen.flipAt 2)) T := by
  unfold T
  rw [rev_mk, act_mk, eq_comm, mk_eq]
  exact ⟨FreeGroup.of 2, 1, .inl rev_entry⟩

end OutF3.CubeLift
