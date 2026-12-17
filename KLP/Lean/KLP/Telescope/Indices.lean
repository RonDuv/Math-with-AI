import KLP.Renewal.Decay

/-! The two stopping indices. All prefix manipulations take place
strictly between length zero and the induction index. -/
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

def start (P l : ℕ) := max P (l+2)
def stop (C₁ j : ℕ) := j / (C₁+1)
def factorN (C₁ : ℕ) := 2 * (C₁+1)

variable {P l C₁ j p N : ℕ}

theorem start_ge (P l : ℕ) : P ≤ start P l := le_max_left ..
theorem start_long (P l : ℕ) : l+2 ≤ start P l := le_max_right ..
theorem start_le (hP : 4 ≤ P) (l : ℕ) : start P l ≤ P + l := by
  unfold start
  omega

theorem prefix_long (hp : p ≤ stop C₁ j) : C₁*p ≤ j-p := by
  have h := (Nat.le_div_iff_mul_le (by omega : 0 < C₁+1)).mp hp
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at h
  omega

theorem prefix_ge (hc : 1 ≤ C₁) (hp : p ≤ stop C₁ j) : p ≤ j-p :=
  le_trans (Nat.le_mul_of_pos_left p hc) (prefix_long hp)

theorem prefix_pos (hc : 1 ≤ C₁) (hp : p ≤ stop C₁ j) (hp' : 1 ≤ p) : 1 ≤ j-p :=
  hp'.trans (prefix_ge hc hp)

theorem stop_le (C₁ j : ℕ) : stop C₁ j ≤ j := Nat.div_le_self _ _

theorem factor_ge (C₁ : ℕ) : C₁+1 ≤ factorN C₁ := by unfold factorN; omega

theorem stop_cover (h : stop C₁ j < p) : j ≤ (C₁+1)*p := by
  refine le_of_lt ?_
  rw [Nat.mul_comm,← Nat.div_lt_iff_lt_mul (by omega : 0 < C₁+1)]
  exact h

theorem early_cover (hP : 4 ≤ P) (h : stop C₁ j < start P l) :
    j ≤ factorN C₁ * (P+l) :=
  (stop_cover h).trans (Nat.mul_le_mul (factor_ge _) (start_le hP l))

theorem late_cover (h : 1 ≤ stop C₁ j) : j ≤ factorN C₁ * stop C₁ j := by
  refine (stop_cover (Nat.lt_succ_self (stop C₁ j))).trans ?_
  rw [factorN,Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem late_cover_real (h : 1 ≤ stop C₁ j) :
    (j:ℝ) ≤ (factorN C₁:ℝ) * stop C₁ j := by exact_mod_cast late_cover h

theorem cover_radius {D : ℝ} (h : 1 ≤ stop C₁ j) (hD : 56 * (factorN C₁:ℝ) ≤ D) :
    28 * ((j-stop C₁ j:ℕ):ℝ) ≤ D * stop C₁ j / 2 := by
  have hn : ((j-stop C₁ j:ℕ):ℝ) ≤ j := by exact_mod_cast Nat.sub_le j _
  linarith [late_cover_real h, mul_le_mul_of_nonneg_right hD
    (by positivity : (0:ℝ) ≤ stop C₁ j)]

theorem cover_high {C D : ℝ} (hC : 1 ≤ C) (hl : l ≤ stop C₁ j) (h : 1 ≤ stop C₁ j)
    (hD : 2 * (C+1) * ((factorN C₁:ℝ)+1) ≤ D) :
    (C+1) * ((j:ℝ)+l) ≤ D * stop C₁ j / 2 := by
  have hn : (j:ℝ)+l ≤ ((factorN C₁:ℝ)+1) * stop C₁ j := by
    rw [add_mul,one_mul]
    exact add_le_add (late_cover_real h) (by exact_mod_cast hl)
  linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ C+1 by linarith),
    mul_le_mul_of_nonneg_right hD (by positivity : (0:ℝ) ≤ stop C₁ j)]

end KLP.Telescope
