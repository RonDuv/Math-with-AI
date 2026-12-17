import Ray.Machine
import Ray.Flow

/-! The finite matching process and its difference equations at vertices. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray
open Classical

variable {J Y : Type}

namespace Machine
variable (M : Machine J Y)

theorem mark_pay (m : Mark J) (y : Y) : M.pay (M.mark m y) = M.pay y := by
  rcases m with _|⟨j,b⟩
  · rfl
  · exact M.preserve j b y

theorem update_pay (G : Geometry J) (x : Vertex J) (y : Y) (s : Option Color) :
    M.pay (M.update G x y s) ≤ M.pay y := by
  cases s with
  | some c => exact (M.mark_pay _ y).le
  | none =>
    simp only [update]
    split
    · exact M.decrease y
    · exact le_rfl

variable (G : Geometry J) (W : Charge)

def physical : Flow (Vertex J × Y) (Option Color) where
  r := {
    wt := rate W.ε W.w
    total := W.M
    nn := fun a => (W.rate_pos a).le
    hs := hasSum_fintype _
  }
  pos := W.total_pos
  step := fun z s => ((G.go z.1 s).1, M.update G z.1 z.2 s)
  pay := fun z => M.pay z.2
  nn := fun z => M.nonneg z.2
  bound := fun z => M.le_one z.2
  dec := fun z s => M.update_pay G z.1 z.2 s

theorem value_eq (x : Vertex J) (y : Y) (n : ℕ) :
    (M.physical G W).value n (x,y) = W.law.E n (M.run G x y) := by
  induction n generalizing x y with
  | zero => rw [Bank.Law.zero]; rfl
  | succ n ih =>
    rw [Flow.value, Flow.act, tsum_fintype, Bank.Law.cons]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    change rate W.ε W.w s * (M.physical G W).value n
      ((G.go x s).1, M.update G x y s) * W.M⁻¹ =
      (rate W.ε W.w s / W.M) * W.law.E n (fun u => M.run G x y (s::u))
    simp only [run, ih]
    ring


variable (f : Vertex J × Y → ℝ)

def diff (x : Vertex J) (y : Y) (s : Option Color) : ℝ :=
  f ((G.go x s).1, M.update G x y s) - f (x,y)

def lap (x : Vertex J) (y : Y) : ℝ :=
  ∑ s, rate W.ε W.w s * M.diff G f x y s

theorem harmonic_iff : (M.physical G W).Harmonic f ↔
    ∀ x y, M.lap G W f x y = 0 := by
  have he (x : Vertex J) (y : Y) :
      M.lap G W f x y =
        (∑ s, rate W.ε W.w s * f ((G.go x s).1, M.update G x y s)) -
          W.M * f (x,y) := by
    simp only [lap, diff, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  constructor
  · intro h x y
    rw [he, sub_eq_zero]
    exact (hasSum_fintype _).unique (h (x,y))
  · rintro h ⟨x,y⟩
    have hx := h x y
    rw [he, sub_eq_zero] at hx
    exact hx ▸ (hasSum_fintype _)

def flux (x : Vertex J) (y : Y) (t : Option Bool) : ℝ :=
  ∑ b, M.diff G f x y (some (t,b))

theorem lap_sum (x : Vertex J) (y : Y) :
    M.lap G W f x y = W.ε * M.diff G f x y none + M.flux G f x y none +
      ∑ t, W.w t * M.flux G f x y (some t) := by
  rw [lap, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [rate, one_mul, flux, Finset.mul_sum, add_assoc]

theorem flux_pair (x : Vertex J) (y : Y) (t : Option Bool) (b : Bool) :
    M.flux G f x y t = M.diff G f x y (some (t,b)) +
      M.diff G f x y (some (t,!b)) := by
  rw [flux, Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  · rfl

theorem diff_stay {x : Vertex J} {c : Color}
    (h : G.step x c = (x, none)) (y : Y) :
    M.diff G f x y (some c) = 0 := by simp [diff, Geometry.go, update, h, mark]

theorem flux_stay {x : Vertex J} {t : Option Bool}
    (h : ∀ b, G.step x (t,b) = (x, none)) (y : Y) :
    M.flux G f x y t = 0 := Finset.sum_eq_zero fun b _ => M.diff_stay G f (h b) y


theorem one_flux {x : Vertex J} {t : Bool}
    (h : ∀ t' : Bool, t' ≠ t → ∀ b, G.step x (some t',b) = (x, none)) (y : Y) :
    (∑ i, W.w i * M.flux G f x y (some i)) = W.w t * M.flux G f x y (some t) := by
  apply Finset.sum_eq_single t
  · intro b _ hb
    rw [M.flux_stay G f (h b hb) y, mul_zero]
  · simp

theorem flux_line (z : ℤ) (y : Y) :
    M.flux G f (.inl z) y none =
      f (.inl (z+1),y) + f (.inl (z-1),y) - 2*f (.inl z,y) := by
  rw [M.flux_pair _ _ _ _ _ (phase z)]
  have hh : phase z ≠ !phase z := by cases phase z <;> decide
  simp only [diff, Geometry.go, update, Geometry.step_horizontal, mark, advance,
    ite_true, ite_eq_right hh]
  ring

theorem line_lap (z : ℤ) (y : Y) :
    M.lap G W f (.inl z) y =
      (if z = 0 then W.ε * (f (.inl z,M.write y) - f (.inl z,y)) else 0) +
        (f (.inl (z+1),y) + f (.inl (z-1),y) - 2*f (.inl z,y)) +
      match G.locate z with
      | none => 0
      | some j => W.w (G.kind j) * M.flux G f (G.joint j) y (some (G.kind j)) := by
  rw [lap_sum, flux_line]
  have h : W.ε * M.diff G f (.inl z) y none =
      if z = 0 then W.ε * (f (.inl z,M.write y) - f (.inl z,y)) else 0 := by
    by_cases hz : z=0 <;> simp [diff, Geometry.go, update, root, hz]
  rw [h]
  congr 1
  cases hz : G.locate z with
  | none =>
    apply Finset.sum_eq_zero
    intro t _
    rw [M.flux_stay G f (t := some t) (by intro b; simp [Geometry.step,hz]) y, mul_zero]
  | some j =>
    rw [← G.pos_of_locate hz]
    exact M.one_flux G W f (x := G.joint j) (t := G.kind j)
      (by intro t ht b; simp [Geometry.step, Geometry.joint, Ne.symm ht]) y


theorem site_lap (j : J) (d : ℕ) (y : Y) :
    M.lap G W f (.inr (j,d)) y =
      W.w (G.kind j) * M.flux G f (.inr (j,d)) y (some (G.kind j)) := by
  rw [lap_sum, M.flux_stay G f (t := none) (x := .inr (j,d)) (by intro b; rfl),
    M.one_flux G W f (t := G.kind j) (by intro t ht b; simp [Geometry.step, Ne.symm ht]) y]
  simp [diff, Geometry.go, update, root]

theorem outside_lap (j : J) (d : ℕ) (hd : ¬ (0 < d ∧ d < G.len j)) (y : Y) :
    M.lap G W f (.inr (j,d)) y = 0 := by
  rw [site_lap, M.flux_stay G f (x := .inr (j,d)) (t := some (G.kind j))
    (by intro b; simp [Geometry.step, hd]) y, mul_zero]

end Machine
end LiouvilleProblem.Ray
