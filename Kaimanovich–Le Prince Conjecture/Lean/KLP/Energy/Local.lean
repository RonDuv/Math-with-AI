import KLP.Energy.Ball
import KLP.Energy.Iterate
import KLP.Renewal.Decay

/-! Propagation of the induction hypothesis to balls at every fixed
exponential scale in the number of initial steps. -/
open KLP.Haar KLP.Exterior KLP.Scalar KLP.Energy KLP.Renewal MeasureTheory
open scoped KLP.Haar.Borel QuotientGroup
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L C B a T M : ℝ} {w : Walk Γ R L}

def IH (w : Walk Γ R L) (a M : ℝ) (N : ℕ) : Prop :=
  ∀ m < N, w.energy a m ≤ (M * decay m)^2

theorem decay_iter (n s : ℕ) : decay n ≤ 4^s * decay (n+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (decay_compare (by omega)) (by positivity))

def ballCost (C B : ℝ) (s : ℕ) : ℝ := (4*C)^(2*s) * (2^22 * B + 144)

theorem ballCost_nonneg (hC : 0 ≤ C) (hB : 0 ≤ B) (s : ℕ) : 0 ≤ ballCost C B s := by
  unfold ballCost
  positivity

theorem ball_short (hb : Bounds w C) (hB : VolumeBound B) (hp : 0 ≤ B)
    (ha : 0 ≤ a) (ha' : 2*a ≤ 1) (hM : 1 ≤ M) {n s : ℕ} (hn : n ≤ s) (x : K) (T : ℝ) :
    (∫ k in flagBall x (Real.exp (-T)), w.angular a n k ∂rotationHaar 7)
    ≤ ballCost C B s * Real.exp (-T) ^ 21 * (M * decay n)^2 := by
  have hc := hb.pos
  have hm : (Energy.window a).real Set.univ ≤ 1 := by
    rw [window_mass ha]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) ha')
  have hM' := zero_le_one.trans hM
  have hd : 1 ≤ 4^s * (M * decay n) := by
    have htt := decay_iter 0 s
    rw [decay_zero, zero_add] at htt
    exact htt.trans (mul_le_mul_of_nonneg_left ((decay_anti hn).trans
      (le_mul_of_one_le_left (decay_nonneg _) hM)) (by positivity))
  refine (integral_mono (w.angular_integrable _ _).restrict (integrable_const ((C^s)^2))
    (fun k => (angular_bound hb a n k).trans ((mul_le_of_le_one_left (sq_nonneg _) hm).trans
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hb.one_le hn) 2)))).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  have hcc : B ≤ 2^22 * B + 144 := by linarith
  have hd' : 1 ≤ (4^s * (M * decay n))^2 := one_le_pow₀ hd
  refine (mul_le_mul_of_nonneg_right (hB x _ (Real.exp_pos _).le) (sq_nonneg _)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hcc (by positivity))
    (le_mul_of_one_le_right (sq_nonneg (C ^ s)) hd') (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [ballCost, Nat.mul_comm, pow_mul, mul_pow (4:ℝ) C]
  ring


variable [DiscreteTopology Γ] [CompactSpace (G 7 ⧸ Γ)]

theorem ball_long (hb : Bounds w C) (hc : C ≤ Real.exp (R/32)) (hB : VolumeBound B)
    (hp : 0 ≤ B) (hM : 0 ≤ M) (n s : ℕ)
    (hs : 704*T ≤ R*s) (hE : w.energy a n ≤ (M * decay n)^2) (x : K) :
    (∫ k in flagBall x (Real.exp (-T)), w.angular a (n+s) k ∂rotationHaar 7)
    ≤ ballCost C B s * Real.exp (-T) ^ 21 * (M * decay (n+s))^2 := by
  have hc' := hb.pos
  refine (energy_on hb a n s (Energy.bump_continuous x T) (Energy.bump_nonneg _ _)
    (flagBall_closed _ _).measurableSet (Energy.bump_one x T) (primal_ball hb hc hB s hs x)).trans ?_
  have hd := hE.trans (pow_le_pow_left₀ (mul_nonneg hM (decay_nonneg n))
    (mul_le_mul_of_nonneg_left (decay_iter n s) hM) 2)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ C^s * (2^22*B+144) * Real.exp (-T)^21)) (by positivity)).trans_eq ?_
  rw [ballCost, Nat.mul_comm 2 s, pow_mul, mul_pow (4:ℝ) C]
  ring

theorem IH.ball {N : ℕ} (ih : w.IH a M N) (hb : Bounds w C)
    (hc : C ≤ Real.exp (R/32)) (hB : VolumeBound B) (hp : 0 ≤ B)
    (ha : 0 ≤ a) (ha' : 2*a ≤ 1) (hM : 1 ≤ M)
    {n : ℕ} (hn : n < N) (s : ℕ) (hs : 704*T ≤ R*s) (x : K) :
    (∫ k in flagBall x (Real.exp (-T)), w.angular a n k ∂rotationHaar 7)
    ≤ ballCost C B s * Real.exp (-T) ^ 21 * (M * decay n)^2 := by
  rcases le_total n s with h|h
  · exact ball_short hb hB hp ha ha' hM h x T
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm s j]
    exact ball_long hb hc hB hp (zero_le_one.trans hM) j s hs (ih j (by omega)) x

end KLP.Shell.Walk
