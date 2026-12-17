import Ray.Interpolation

/-! Elimination of each cycle by minimizing its interior to one interval. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Classical

variable {J Y : Type}
namespace Machine
variable (M : Machine J Y) (G : Geometry J) (W : Charge)
    (f : Vertex J × Y → ℝ)

/-- Read the cycle as an interval. The label of the decreasing edge from 1 to 0
    has been absorbed into the value at zero. -/
def arc (j : J) (y : Y) (d : ℕ) :=
  if d=0 then f (G.joint j,M.turn j false y) else f (G.atCycle j d,y)

@[simp] theorem arc_zero (j : J) (y : Y) :
    M.arc G f j y 0 = f (G.joint j,M.turn j false y) := by simp [arc]

theorem arc_end (j : J) (y : Y) :
    M.arc G f j y (G.len j) = f (G.joint j,y) := by
  have hl := G.len_ge j
  simp [arc, show G.len j ≠ 0 by omega]

theorem arc_inside (j : J) (y : Y) {d : ℕ} (hd : 0 < d) (hu : d < G.len j) :
    M.arc G f j y d = f (.inr (j,d),y) := by
  rw [arc, ite_eq_right hd.ne', G.inside_cycle j hd hu]

theorem arc_lap (j : J) (y : Y) (d : ℕ) (hd : d+2 ≤ G.len j) :
    M.lap G W f (.inr (j,d+1)) y = W.w (G.kind j) *
      (M.arc G f j y (d+2) + M.arc G f j y d - 2 * M.arc G f j y (d+1)) := by
  have h : d+1 < G.len j := hd
  rw [site_lap, M.flux_pair _ _ _ _ _ (phase (d+1:ℕ))]
  have hbi : (!phase ((d+1:ℕ):ℤ)) = phase d := by simp
  rw [hbi]
  congr 1
  simp only [diff, update, Geometry.go, ← G.inside_cycle j (Nat.succ_pos d) h,
    G.step_forward j h, G.step_backward j (by omega : d < G.len j)]
  cases d <;> simp [arc, mark] <;> ring


def Interpolated : Prop :=
  ∀ j y d, d ≤ G.len j →
    M.arc G f j y d = affine (f (G.joint j,M.turn j false y)) (f (G.joint j,y)) (G.len j) d

theorem interp_of_lap (h : ∀ x y, M.lap G W f x y = 0) : M.Interpolated G f := by
  intro j y d hd
  rw [← M.arc_end G f j y, ← M.arc_zero G f j y]
  apply interpolate _ (by have := G.len_ge j; omega) _ hd
  intro n hn
  have he := h (.inr (j,n+1)) y
  rw [M.arc_lap G W f j y n hn] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (W.w_pos _).ne')

theorem lap_of_interp (h : M.Interpolated G f) (j : J) (y : Y) (d : ℕ) :
    M.lap G W f (.inr (j,d)) y = 0 := by
  by_cases hd : 0 < d ∧ d < G.len j
  · obtain _|d := d
    · omega
    have hh : d+2 ≤ G.len j := hd.2
    rw [M.arc_lap _ _ _ j y d hh, h _ _ _ hh, h _ _ _ (by omega),
      h _ _ _ (by omega), affine_mid, sub_self, mul_zero]
  · exact M.outside_lap G W f j d hd y


theorem flux_joint (h : M.Interpolated G f) (j : J) (y : Y) :
    M.flux G f (G.joint j) y (some (G.kind j)) =
      (f (G.joint j, M.turn j true y) + f (G.joint j,M.turn j false y) -
        2*f (G.joint j,y)) / G.len j := by
  have hl := G.len_ge j
  have hp : (0:ℝ) < G.len j := by exact_mod_cast (show 0 < G.len j by omega)
  have h1 := h j (M.turn j true y) 1 (by omega)
  have h2 := h j y (G.len j - 1) (by omega)
  rw [M.arc_inside G f _ _ (by omega) (by omega),
    show M.turn j false (M.turn j true y) = y from M.undo j true y] at h1
  rw [M.arc_inside G f _ _ (by omega) (by omega)] at h2
  rw [flux, Fintype.sum_bool]
  simp only [diff, Geometry.go, update, G.step_joint, Geometry.depart, mark, ↓reduceIte,
    Bool.false_eq_true, h1, h2, affine, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ G.len j)]
  field_simp
  ring


variable (u : ℤ → Y → ℝ)

def fill : Vertex J × Y → ℝ
  | (.inl z, y) => u z y
  | (.inr (j,d), y) =>
    if d ≤ G.len j then affine (u (G.pos j) (M.turn j false y)) (u (G.pos j) y)
      (G.len j) d else 0

@[simp] theorem fill_line (z : ℤ) (y : Y) : M.fill G u (.inl z,y) = u z y := rfl

theorem fill_ok (h : ∀ z y, 0 ≤ u z y ∧ u z y ≤ M.pay y) :
    (M.physical G W).Ok (M.fill G u) := by
  rintro ⟨z|⟨j,d⟩,y⟩
  · exact h z y
  · change 0 ≤ M.fill G u (.inr (j,d),y) ∧ M.fill G u (.inr (j,d),y) ≤ M.pay y
    rw [fill]
    split
    next hd =>
      have ha := h (G.pos j) (M.turn j false y)
      rw [M.preserve] at ha
      exact affine_bounds ha (h _ y) hd
    · exact ⟨le_rfl, M.nonneg _⟩

theorem fill_interp : M.Interpolated G (M.fill G u) := by
  intro j y d hd
  by_cases h0 : d = 0
  · subst d
    simp
  by_cases he : d = G.len j
  · subst d
    rw [arc_end, affine_end _ _ (by have := G.len_ge j; omega)]
  rw [arc_inside _ _ _ _ _ (by omega) (by omega), fill, ite_eq_left hd]
  rfl

end Machine
end LiouvilleProblem.Ray
