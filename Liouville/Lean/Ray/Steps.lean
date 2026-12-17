import Ray.Basic

/-! Local movement and reversal for a fixed matching. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Classical

variable {J : Type}

def revMark (x : Mark J) : Mark J := x.map fun p => (p.1, !p.2)

@[simp] theorem revMark_none : revMark (none : Mark J) = none := rfl
@[simp] theorem revMark_some (j : J) (t : Bool) :
    revMark (some (j,t)) = some (j,!t) := rfl

@[simp] theorem phase_zero : phase 0 = true := rfl
@[simp] theorem phase_add_one (z : ℤ) : phase (z+1) = !phase z := by
  by_cases h : z%2 = 0
  · simp [phase,h,show (z+1)%2 ≠ 0 by omega]
  · simp [phase,h,show (z+1)%2 = 0 by omega]
@[simp] theorem phase_sub_one (z : ℤ) : phase (z-1) = !phase z := by
  by_cases h : z%2 = 0
  · simp [phase,h,show (z-1)%2 ≠ 0 by omega]
  · simp [phase,h,show (z-1)%2 = 0 by omega]

@[simp] theorem advance_twice (b : Bool) (z : ℤ) : advance b (advance b z) = z := by
  unfold advance
  split <;> cases b <;> simp_all

namespace Geometry
variable (G : Geometry J)

@[simp] theorem locate_pos (j : J) : G.locate (G.pos j) = some j := by
  unfold locate
  split
  next h =>
    congr 1
    exact G.inj (by exact_mod_cast h.choose_spec)
  next h => exact (h ⟨j,rfl⟩).elim

theorem pos_of_locate {z : ℤ} {j : J} (h : G.locate z = some j) : (G.pos j : ℤ) = z := by
  unfold locate at h
  split at h
  next hs =>
    obtain rfl := Option.some.inj h
    exact hs.choose_spec
  · contradiction

theorem locate_none {z : ℤ} (h : ∀ j, (G.pos j : ℤ) ≠ z) : G.locate z = none := by
  simp [locate,h]

@[simp] theorem start_cycle (j : J) : G.atCycle j 0 = G.joint j := by simp [atCycle]
@[simp] theorem end_cycle (j : J) : G.atCycle j (G.len j) = G.joint j := by simp [atCycle]

theorem inside_cycle (j : J) {d : ℕ} (hd : 0 < d) (hl : d < G.len j) :
    G.atCycle j d = .inr (j,d) := by simp [atCycle,hd,hl]

theorem step_horizontal (z : ℤ) (b : Bool) :
    G.step (.inl z) (none,b) = (.inl (advance b z), none) := rfl

theorem step_joint (j : J) (b : Bool) :
    G.step (G.joint j) (some (G.kind j),b) = G.depart j b := by
  simp [joint, step]

theorem step_inside (j : J) {d : ℕ} (hd : 0 < d) (hl : d < G.len j) (b : Bool) :
    G.step (.inr (j,d)) (some (G.kind j),b) =
      if phase d = b then (G.atCycle j (d+1), none)
      else (G.atCycle j (d-1), if d = 1 then some (j,false) else none) := by
  simp [step, hd, hl]


theorem step_forward (j : J) {d : ℕ} (hd : d < G.len j) :
    G.step (G.atCycle j d) (some (G.kind j),phase d) =
      (G.atCycle j (d+1), if d=0 then some (j,true) else none) := by
  by_cases hz : d = 0
  · subst d
    have hl := G.len_ge j
    rw [start_cycle, step_joint, inside_cycle G j (by omega) (by omega)]
    rfl
  · have hp : 0 < d := by omega
    rw [G.inside_cycle j hp hd, G.step_inside j hp hd]
    simp [hz]

theorem step_backward (j : J) {d : ℕ} (hd : d < G.len j) :
    G.step (G.atCycle j (d+1)) (some (G.kind j),phase d) =
      (G.atCycle j d, if d=0 then some (j,false) else none) := by
  by_cases hz : d+1 = G.len j
  · have hl := G.len_ge j
    have hp : phase d = false := by
      have he := G.len_even j
      unfold phase
      simp
      omega
    rw [hz, end_cycle, step_joint, hp, inside_cycle G j (by omega) hd]
    simp [depart, show d ≠ 0 by omega, ← hz]
  · have hu : d+1 < G.len j := by omega
    rw [G.inside_cycle j (by omega) hu, G.step_inside j (by omega) hu]
    simp

private theorem undo_forward (j : J) (d : ℕ) (hd : d < G.len j) :
    let c : Color := (some (G.kind j), phase d)
    let p := G.step (G.atCycle j d) c
    G.step p.1 c = (G.atCycle j d, revMark p.2) := by
  dsimp only
  rw [G.step_forward j hd, G.step_backward j hd]
  split <;> rfl

private theorem undo_backward (j : J) (d : ℕ) (hd : d < G.len j) :
    let c : Color := (some (G.kind j), phase d)
    let p := G.step (G.atCycle j (d+1)) c
    G.step p.1 c = (G.atCycle j (d+1), revMark p.2) := by
  dsimp only
  rw [G.step_backward j hd, G.step_forward j hd]
  split <;> rfl


theorem step_undo (x : Vertex J) (c : Color) :
    G.step (G.step x c).1 c = (x, revMark (G.step x c).2) := by
  have stay (h : G.step x c = (x,none)) :
      G.step (G.step x c).1 c = (x, revMark (G.step x c).2) := by
    rw [h]
    exact h
  rcases c with ⟨_|t,b⟩
  · cases x with
    | inl z => simp [step_horizontal]
    | inr p => exact stay rfl
  · cases x with
    | inl z =>
      cases hz : G.locate z with
      | none => exact stay (by simp [step,hz])
      | some j =>
        by_cases he : G.kind j = t
        · subst t
          rw [← G.pos_of_locate hz]
          have hl := G.len_ge j
          cases b
          · have he := G.len_even j
            have hp : phase ((G.len j - 1 : ℕ) : ℤ) = false := by
              unfold phase
              simp
              omega
            have hu := G.undo_backward j (G.len j-1) (by omega)
            rw [hp, Nat.sub_add_cancel (by omega), G.end_cycle] at hu
            exact hu
          · exact G.undo_forward j 0 (by omega)
        · exact stay (by simp [step, hz, he])
    | inr p =>
      obtain ⟨j,d⟩ := p
      by_cases h : 0 < d ∧ d < G.len j ∧ G.kind j = t
      · obtain ⟨hpos,hlt,rfl⟩ := h
        rw [← G.inside_cycle j hpos hlt]
        by_cases he : phase d = b
        · subst b
          exact G.undo_forward j d hlt
        · obtain _|d := d
          · omega
          have hb : phase d = b := by
            simp only [Nat.cast_succ, phase_add_one] at he
            cases b <;> simp_all
          rw [← hb]
          exact G.undo_backward j d (by omega)
      · exact stay (by simp [step, h])

theorem go_undo (x : Vertex J) (s : Option Color) :
    G.go (G.go x s).1 s = (x, revMark (G.go x s).2) := by
  cases s with
  | none => rfl
  | some c => exact G.step_undo x c

end Geometry
end LiouvilleProblem.Ray
