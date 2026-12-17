import Schedule.Basics

/-! Rank, capacity and collision inequalities. The exact relation
b · dim(V) · m³ = k · 100 / δ³ determines the previous torus size. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor.Schedule

variable {b β δ : ℝ} {k n m : ℕ}

private theorem cap_estimate {C D : ℕ}
    (hb : 0 < b) (hb' : b ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hk : 0 < k) (hC : b * C ≤ 1)
    (hD : (D:ℝ) ≤ (1 + 4/b)/δ + 1)
    (he : b * (n:ℝ) * (m:ℝ)^3 = k * (100 / δ^3)) :
    k*D + C ≤ n * m^3 := by
  have hd3 : δ^3 ≤ δ := pow_le_of_le_one hd.le hd' (by decide)
  have hd3' : δ^3 ≤ 1 := hd3.trans hd'
  have kd : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc : b * (D:ℝ) * δ^3 ≤ 6 := by
    calc
      _ ≤ b * ((1 + 4/b)/δ + 1) * δ := by gcongr
      _ = b + 4 + b*δ := by field_simp
      _ ≤ _ := by linarith [mul_le_of_le_one_right hb.le hd']
  have ha : b * C * δ^3 ≤ 1 := (mul_le_of_le_one_right (by positivity) hd3').trans hC
  have hf : b * (k*D+(C:ℝ)) * δ^3 ≤ b * ((n:ℝ)*m^3) * δ^3 := by
    rw [← mul_assoc b (n:ℝ), he, mul_assoc (k:ℝ), div_mul_cancel₀ _ (by positivity)]
    linarith only [kd,ha,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) k)]
  exact_mod_cast le_of_mul_le_mul_left (le_of_mul_le_mul_right hf (by positivity)) hb

theorem capacity {C : ℕ}
    (hb : 0 < b) (hb' : b ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hk : 0 < k) (hC : b * C ≤ 1) (hβ : b/2 ≤ β)
    (he : b * (n:ℝ) * (m:ℝ)^3 = k * (100 / δ^3)) :
    ∃ D : ℕ, 0 < D ∧ 1 + 2 * (1 / β) ≤ δ * D ∧ k*D + C ≤ n * m^3 := by
  let D := ⌈(1 + 4/b)/δ⌉₊
  refine ⟨D, Nat.ceil_pos.mpr (by positivity), ?_, cap_estimate hb hb' hd hd' hk hC
    (Nat.ceil_lt_add_one (by positivity)).le he⟩
  have h₁ : 2 * (1/β) ≤ 4/b := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) hb]
    linarith
  exact (add_le_add_right h₁ 1).trans
    (((div_le_iff₀ hd).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _))


theorem collisions {a : ℝ}
    (hb : 0 < b) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hk : 0 < k) (hn : 0 < n) (hm : 0 < m)
    (ha : a * (n:ℝ) ≤ 2)
    (he : b * (n:ℝ) * (m:ℝ)^3 = k * (100 / δ^3)) :
    2 * (8/(m:ℝ)^3) * (a / b) ≤ 2*δ := by
  have hd3 : δ^3 ≤ δ := pow_le_of_le_one hd.le hd' (by decide)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : 16 * a * n * δ^3 ≤ (2*δ)* (k*100) := by
    have ha' := mul_le_mul_of_nonneg_right ha (pow_nonneg hd.le 3)
    linarith only [ha',hd3,hd,mul_le_mul_of_nonneg_right hk1 hd.le]
  apply le_of_mul_le_mul_right _ (show 0 < b * (n:ℝ) * m^3 * δ^3 by positivity)
  calc
    _ = 16*a*n*δ^3 := by field_simp; ring
    _ ≤ (2*δ)*(k*100) := h
    _ = _ := by rw [he, mul_assoc (k:ℝ), div_mul_cancel₀ _ (by positivity)]

theorem rank_small {r L : ℝ} {D : ℕ}
    (hd : 0 < δ) (hL : 0 < L)
    (h : 8 * (D:ℝ) * k * (100 / δ^3) * r ≤ δ^4 * L)
    (he : b * (n:ℝ) * (m:ℝ)^3 = k * (100 / δ^3)) :
    b / (δ^3*L) * (((D * (n * m^3) : ℕ) : ℝ)*r) ≤ δ := by
  push_cast
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ = (D:ℝ) * (b*n*m^3) * r := by ring
    _ ≤ _ := by rw [he]; linarith only [h,mul_pos (pow_pos hd 4) hL]

end LiouvilleProblem.Tensor.Schedule
