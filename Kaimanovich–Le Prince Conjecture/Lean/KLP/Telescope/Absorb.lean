import KLP.Telescope.Cost

/-! Absorb the five terms in one packet budget. All powers refer to the
original integer indices, so the bounds are uniform through the reset time. -/
open KLP.Renewal
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope.Cost

variable {A C Y I F M a R η ε u D : ℝ} {P C₁ p l j : ℕ}
    (c : Cost A C Y I F C₁) (r : Rates A a R η ε u P) (hM : 1 ≤ M)
include c r hM

theorem early (hP : 4 ≤ P) (h : stop C₁ j < start P l) :
    C^j * u * Real.exp (-η*R*l) ≤ budget a M j l := by
  have hu := r.gain
  have hC := c.power c.C_pos.le (le_add_of_nonneg_right zero_le_one) (early_cover hP h)
  calc
    _ ≤ A^(P+l) * decay j * u * Real.exp (-η*R*l) := by gcongr
    _ = (A^(P+l) * u * Real.exp (-η*R*l)) * decay j := by ring
    _ ≤ (a * decay l) * decay j :=
      mul_le_mul_of_nonneg_right (r.first le_rfl) (decay_nonneg _)
    _ = a * (decay j * decay l) := by ring
    _ ≤ budget a M j l := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right r.pos.le hM) (mul_nonneg (decay_nonneg _) (decay_nonneg _))

theorem start_bound (hP : 4 ≤ P) (j l : ℕ) :
    Y^(start P l) * M * decay (j-start P l) *
      (C^(start P l) * u * Real.exp (-η*R*l)) ≤ budget a M j l := by
  have hu := r.gain
  have hM' := zero_le_one.trans hM
  let p := start P l
  calc
    _ = (Y^p * C^p * decay (j-p)) * (M * u * Real.exp (-η*R*l)) := by dsimp [p]; ring
    _ ≤ (A^p * decay j) * (M * u * Real.exp (-η*R*l)) :=
      mul_le_mul_of_nonneg_right (c.near_power j p) (by positivity)
    _ = (A^p * u * Real.exp (-η*R*l)) * (M * decay j) := by ring
    _ ≤ (a * decay l) * (M * decay j) :=
      mul_le_mul_of_nonneg_right (r.first (start_le hP l)) (mul_nonneg hM' (decay_nonneg _))
    _ = budget a M j l := by unfold budget; ring

theorem edge_bound (j l : ℕ) (hp : 1 ≤ p) :
    I * (Real.exp (-ε*R*p) * M * decay (j-p+1) *
      (C^p * Real.exp (-η*R*l))) ≤ budget a M j l * ((1:ℝ)/2)^p := by
  have hM' := zero_le_one.trans hM
  calc
    _ = (I * C^p * decay (j-p+1)) * (Real.exp (-ε*R*p) * M * Real.exp (-η*R*l)) := by ring
    _ ≤ (A^p * decay j) * (Real.exp (-ε*R*p) * M * Real.exp (-η*R*l)) :=
      mul_le_mul_of_nonneg_right (c.net_power j hp) (by positivity)
    _ = (A^p * Real.exp (-ε*R*p) * Real.exp (-η*R*l)) * (M * decay j) := by ring
    _ ≤ (a * ((1:ℝ)/2)^p * decay l) * (M * decay j) :=
      mul_le_mul_of_nonneg_right (r.small r.edge hp l) (mul_nonneg hM' (decay_nonneg _))
    _ = budget a M j l * ((1:ℝ)/2)^p := by unfold budget; ring

theorem error_bound (j l : ℕ) (hp : 4 ≤ p) :
    Y^p * M * decay (j-p) * (C * Real.exp (-η*R*(((p-2:ℕ):ℝ)+l))) ≤
      budget a M j l * ((1:ℝ)/2)^p := by
  have hM' := zero_le_one.trans hM
  have hc := c.C_pos
  have hy := c.Y_pos
  have hd := decay_nonneg (j-p)
  let e := Real.exp (-η*R*(((p-2:ℕ):ℝ)+l))
  have he : 0 < e := Real.exp_pos _
  calc
    _ ≤ Y^p * M * decay (j-p) * (C^p * e) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_self_pow₀ c.transfer (by omega : p ≠ 0)) he.le) (by positivity)
    _ = (Y^p * C^p * decay (j-p)) * (M * e) := by ring
    _ ≤ (A^p * decay j) * (M * e) :=
      mul_le_mul_of_nonneg_right (c.near_power j p) (by positivity)
    _ = (A^p * e) * (M * decay j) := by ring
    _ ≤ (a * ((1:ℝ)/2)^p * decay l) * (M * decay j) :=
      mul_le_mul_of_nonneg_right (r.small_err hp le_rfl l) (mul_nonneg hM' (decay_nonneg _))
    _ = budget a M j l * ((1:ℝ)/2)^p := by unfold budget; ring

omit c in
private theorem finish {p : ℕ} :
    a * ((1:ℝ)/2)^p * decay l * decay j ≤ budget a M j l := by
  have ha := r.pos
  have h : a * ((1:ℝ)/2)^p ≤ a*M :=
    mul_le_mul_of_nonneg_left ((half_pow_le _).trans hM) ha.le
  rw [mul_assoc _ (decay l),mul_comm (decay l)]
  exact mul_le_mul_of_nonneg_right h (mul_nonneg (decay_nonneg _) (decay_nonneg _))

theorem final_bound (hp : 4 ≤ stop C₁ j) (l : ℕ) :
    (C+1)^j * Real.exp (-η*R*(((stop C₁ j-1:ℕ):ℝ)+l)) ≤ budget a M j l := by
  have hC := c.C_pos
  let p := stop C₁ j
  let e := Real.exp (-η*R*(((p-1:ℕ):ℝ)+l))
  have he : 0 < e := Real.exp_pos _
  have hc := c.power (show 0 ≤ C+1 by positivity) le_rfl (late_cover (by omega : 1 ≤ stop C₁ j))
  calc
    _ ≤ (A^p * decay j) * e := mul_le_mul_of_nonneg_right hc he.le
    _ = A^p * e * decay j := by ring
    _ ≤ a * ((1:ℝ)/2)^p * decay l * decay j :=
      mul_le_mul_of_nonneg_right (r.small_err hp (by omega : stop C₁ j-2 ≤ stop C₁ j-1) l)
        (decay_nonneg _)
    _ ≤ budget a M j l := finish r hM

theorem far_bound (hj : 1 ≤ j) (hl : l ≤ stop C₁ j) (hp : 1 ≤ stop C₁ j)
    (hD : 2 * (C+1) * ((factorN C₁:ℝ)+1) ≤ D) :
    F * Real.exp (C*R*((j:ℝ)+l)) / Real.exp (R*(D*stop C₁ j/2)) ≤ budget a M j l := by
  have h := mul_le_mul_of_nonneg_left (cover_high c.transfer hl hp hD) r.R_pos.le
  rw [mul_div_assoc,← Real.exp_sub]
  calc
    _ ≤ F * Real.exp (-R*((j:ℝ)+l)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) c.far
    _ ≤ (A^j * decay j) * Real.exp (-R*((j:ℝ)+l)) :=
      mul_le_mul_of_nonneg_right (c.remote_power hj) (Real.exp_pos _).le
    _ = A^j * Real.exp (-R*((j:ℝ)+l)) * decay j := by ring
    _ ≤ a * ((1:ℝ)/2)^j * decay l * decay j :=
      mul_le_mul_of_nonneg_right (r.small_high hj l) (decay_nonneg _)
    _ ≤ budget a M j l := finish r hM

end KLP.Telescope.Cost
