import OutF3.Cube.Check
import OutF3.Nielsen.Moves

/-! Orbit representatives for the Nielsen equations and a conjugation. -/

set_option autoImplicit false

namespace OutF3.Cube
open Nielsen Expr

set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

local notation "A" => (pos 0)
local notation "B" => (pos 1)
local notation "C" => (pos 2)

theorem local_independent : Commute (e A B) (e C B) :=
  eq_sound (mv A B * mv C B) (mv C B * mv A B) (by decide +kernel)

theorem local_opposite : Commute (e A B) (e (bar A) C) :=
  eq_sound (mv A B * mv (bar A) C) (mv (bar A) C * mv A B) (by decide +kernel)

theorem local_opposite_same : Commute (e A B) (e (bar A) B) :=
  eq_sound (mv A B * mv (bar A) B) (mv (bar A) B * mv A B) (by decide +kernel)

theorem local_chain : e A B * e B C = e B C * e A C * e A B :=
  eq_sound (mv A B * mv B C) (mv B C * mv A C * mv A B) (by decide +kernel)

theorem local_chainBar : e A B * e (bar B) C = e (bar B) C * e A B * e A (bar C) :=
  eq_sound (mv A B * mv (bar B) C) (mv (bar B) C * mv A B * mv A (bar C))
    (by decide +kernel)

theorem local_inner : e A B * e (bar A) B * e C B * e (bar C) B = 1 :=
  ok_sound (u := mv A B * mv (bar A) B * mv C B * mv (bar C) B) (by decide +kernel)

end OutF3.Cube
