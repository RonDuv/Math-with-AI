import Exterior.TorusEnergy

/-! # Cycle heat kernels and time acceleration -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Tensor.CycleEnergy

variable (m : ℕ) [NeZero m]

/-- The mass function for a walk whose step is zero or minus one. -/
def walk : ℕ → ZMod m → ℝ
  | 0, x => if x = 0 then 1 else 0
  | j+1, x => (walk j x + walk j (x+1))/2

omit [NeZero m] in
theorem walk_nonneg (j : ℕ) (x : ZMod m) : 0 ≤ walk m j x := by
  induction j generalizing x with
  | zero => rw [walk]; split <;> norm_num
  | succ j ih => rw [walk]; exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem walk_sum (j : ℕ) : ∑ x, walk m j x = 1 := by
  induction j with
  | zero => simp [walk]
  | succ j ih =>
    simp only [walk, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, shifted_sum (walk m j) 1, ih]
    norm_num

def peak (j : ℕ) := mass (walk m j)

theorem peak_nonneg (j : ℕ) : 0 ≤ peak m j := by unfold peak mass; positivity

@[simp] theorem peak_zero : peak m 0 = 1 := by simp [peak,mass,walk]

theorem peak_diff (j : ℕ) : grad (walk m j) = 4 * (peak m j - peak m (j+1)) := by
  let f := walk m j
  calc
    _ = ∑ x, (2*(f x)^2 + 2*(f (x+1))^2 - 4*(walk m (j+1) x)^2) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [walk]
      unfold f
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, shifted_sum (fun x => (f x)^2) 1]
      unfold f peak mass
      ring

theorem peak_anti : Antitone (peak m) := by
  apply antitone_nat_of_succ_le
  intro j
  have h : 0 ≤ grad (walk m j) := by unfold grad; positivity
  linarith only [h,peak_diff m j]

theorem peak_cube (j : ℕ) :
    (peak m j)^3 ≤ 4/(m : ℝ)^3 + 64*(peak m j - peak m (j+1)) := by
  have h := mass_cube (walk m j) (walk_nonneg m j) (walk_sum m j)
  rw [peak_diff, inv_pow, ← div_eq_mul_inv] at h
  change (peak m j)^3 ≤ _ at h
  linarith only [h]

/-- The dissipation over P microsteps controls a sample at the end of the block. -/
theorem peak_block (P k : ℕ) :
    (P : ℝ) * (peak m ((k+1)*P))^3 ≤ (P : ℝ) * (4/(m : ℝ)^3) +
      64*(peak m (k*P) - peak m ((k+1)*P)) := by
  have h : (∑ _ ∈ Finset.range P, (peak m ((k+1)*P))^3) ≤
      ∑ i ∈ Finset.range P, (4/(m : ℝ)^3 +
        64*(peak m (k*P+i) - peak m (k*P+(i+1)))) := by
    apply Finset.sum_le_sum
    intro i hi
    have he : k*P + i ≤ (k+1)*P := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left (Finset.mem_range.mp hi).le _
    exact (pow_le_pow_left₀ (peak_nonneg _ _) (peak_anti m he) 3).trans
      (peak_cube m (k*P+i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub'
    (fun i => peak m (k*P+i)) P, Nat.add_zero, ← Nat.succ_mul] at h
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.add_zero, Nat.succ_eq_add_one] using h

theorem peak_sum {δ : ℝ} {P : ℕ} (hP : 0 < P) (hd : 64 ≤ (P : ℝ)*δ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (peak m ((k+1)*P))^3) ≤ 4*(n : ℝ)/(m : ℝ)^3 + δ := by
  have he := Finset.sum_le_sum (s := Finset.range n) (fun k _ => peak_block m P k)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun k => peak m (k*P)) n, Nat.zero_mul, peak_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hP : (0 : ℝ) < P)
  apply he.trans
  rw [mul_add, show (n : ℝ) * (4 / (m : ℝ)^3) = 4*n/(m : ℝ)^3 by ring]
  exact add_le_add le_rfl (by linarith only [hd,peak_nonneg m (n*P)])

/-- The distribution of the difference of two independent copies of the walk. -/
def corr (j : ℕ) (x : ZMod m) := ∑ y, walk m j y * walk m j (y+x)

theorem corr_nonneg (j : ℕ) (x : ZMod m) : 0 ≤ corr m j x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (walk_nonneg _ _ _) (walk_nonneg _ _ _)

theorem corr_le (j : ℕ) (x : ZMod m) : corr m j x ≤ peak m j := by
  have h : (∑ y, 2 * (walk m j y * walk m j (y+x))) ≤
      ∑ y, ((walk m j y)^2 + (walk m j (y+x))^2) :=
    Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (walk m j y - walk m j (y+x))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, shifted_sum (fun y => walk m j y ^ 2) x] at h
  unfold corr peak mass
  linarith only [h]

theorem corr_zero (x : ZMod m) : corr m 0 x = if x = 0 then 1 else 0 := by
  unfold corr
  rw [Finset.sum_eq_single 0]
  · simp [walk]
  · intro y _ hy
    simp [walk,hy]
  · simp

theorem corr_neg (j : ℕ) (x : ZMod m) : corr m j (-x) = corr m j x := by
  unfold corr
  rw [← shifted_sum (fun y => walk m j y * walk m j (y + -x)) x]
  simp [mul_comm]

theorem corr_succ (j : ℕ) (x : ZMod m) :
    corr m (j+1) x = (corr m j x + corr m j (x+1) + corr m j (x-1) + corr m j x)/4 := by
  let f := fun z y => walk m j y * walk m j (y+z)
  calc
    _ = ∑ y, (f x y + f (x+1) y + f (x-1) (y+1) + f x (y+1))/4 := by
      apply Finset.sum_congr rfl
      intro y _
      have h : y+1+(x-1) = y+x := by ring
      have h' : y+1+x = y+x+1 := add_right_comm _ _ _
      simp only [f, h, h', ← add_assoc, walk]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, shifted_sum (f (x-1)) 1, shifted_sum (f x) 1]
      rfl

end LiouvilleProblem.Tensor.CycleEnergy
