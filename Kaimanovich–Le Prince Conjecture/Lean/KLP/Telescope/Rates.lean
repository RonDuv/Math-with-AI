import KLP.Renewal.Decay

/-! Uniform numerical choices for the packet estimate. An arbitrarily small
constant is needed only at the first (fixed or reset-dependent) suffix. -/
open KLP.Renewal Filter
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {A a R η ε u : ℝ} {P p l j : ℕ}

structure Rates (A a R η ε u : ℝ) (P : ℕ) : Prop where
  base : 1 ≤ A
  pos : 0 < a
  unit : a ≤ 1
  large : 1 ≤ R
  eta : 0 < η
  gain : 0 < u
  startup : A^P * u ≤ a
  reset : A * Real.exp (-(η/2)*R) ≤ a/4
  edge : A * Real.exp (-ε*R) ≤ a/4
  high : A * Real.exp (-1*R) ≤ a/4

theorem eventually_exp_small (hA : 1 ≤ A) (ha : 0 < a) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ R : ℝ in atTop, A * Real.exp (-d*R) ≤ a/4 := by
  have hA' : 0 < A := zero_lt_one.trans_le hA
  filter_upwards [eventually_ge_atTop (-Real.log (a/4/A)/d)] with R hR
  rw [mul_comm,← le_div_iff₀ hA',← Real.le_log_iff_exp_le (by positivity)]
  rw [div_le_iff₀ hd] at hR
  linarith

theorem exists_rates (hA : 1 ≤ A) (ha : 0 < a) (ha' : a ≤ 1)
    (hη : 0 < η) (hε : 0 < ε) (P : ℕ) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ R : ℝ in atTop, Rates A a R η ε u P := by
  have hA' : 0 < A := zero_lt_one.trans_le hA
  refine ⟨a / A^P,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_exp_small hA ha (half_pos hη),
    eventually_exp_small hA ha hε,eventually_exp_small hA ha zero_lt_one] with R hR h₁ h₂ h₃
  exact ⟨hA,ha,ha',hR,hη,by positivity,(mul_div_cancel₀ a (by positivity : A^P ≠ 0)).le,h₁,h₂,h₃⟩

theorem decay_shift (j p : ℕ) : decay (j-p) ≤ 4^p * decay j := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',mul_assoc]
    exact (decay_compare (by omega : j-p ≤ 2*(j-(p+1))+1)).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem decay_lower (j : ℕ) : 1 ≤ 4^j * decay j := by
  simpa only [Nat.sub_self,decay_zero] using decay_shift j j

namespace Rates
variable (r : Rates A a R η ε u P)
include r

theorem base_pos : 0 < A := zero_lt_one.trans_le r.base
theorem R_pos : 0 < R := zero_lt_one.trans_le r.large

theorem power_le {z : ℝ} (hz : 0 ≤ z) (h : A*z ≤ a/4) (l : ℕ) :
    A^l * z^l ≤ decay l := by
  rw [← mul_pow]
  have hA := r.base_pos
  have hu : A*z ≤ (1:ℝ)/4 := h.trans (by linarith [r.unit])
  refine (pow_le_pow_left₀ (by positivity) hu l).trans ?_
  rw [div_pow,one_pow,div_le_iff₀ (by positivity),mul_comm]
  exact decay_lower _

theorem exp_le (l : ℕ) : Real.exp (-η*R*l) ≤ (Real.exp (-(η/2)*R))^l := by
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have h := mul_nonneg (mul_pos r.eta r.R_pos).le (by positivity : (0:ℝ) ≤ l)
  linarith

theorem resets (l : ℕ) : Real.exp (-η*R*l) ≤ decay l :=
  (r.exp_le l).trans ((le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ r.base)).trans (r.power_le (Real.exp_pos _).le r.reset l))

theorem first {m : ℕ} (hm : m ≤ P+l) :
    A^m * u * Real.exp (-η*R*l) ≤ a * decay l := by
  have hA := r.base_pos
  have hu := r.gain
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r.base hm) hu.le)
    (r.exp_le l) (Real.exp_pos _).le (by positivity)).trans ?_
  rw [pow_add,mul_right_comm (A^P),mul_assoc]
  exact mul_le_mul r.startup (r.power_le (Real.exp_pos _).le r.reset l)
    (by positivity) r.pos.le

theorem geometric {z : ℝ} (hz : 0 ≤ z) (h : A*z ≤ a/4) (hp : 1 ≤ p) :
    A^p * z^p ≤ a * ((1:ℝ)/2)^p := by
  have hA := r.base_pos
  have ha := r.pos
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (h.trans (show a/4 ≤ a*(1/2) by linarith)) p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one ha.le r.unit (by omega : p ≠ 0))
    (by positivity)

theorem small {d : ℝ} (hd : A * Real.exp (-d*R) ≤ a/4) (hp : 1 ≤ p) (l : ℕ) :
    A^p * Real.exp (-d*R*p) * Real.exp (-η*R*l) ≤ a * ((1:ℝ)/2)^p * decay l := by
  rw [mul_comm (-d*R),Real.exp_nat_mul]
  exact mul_le_mul (r.geometric (Real.exp_pos _).le hd hp) (r.resets l)
    (Real.exp_pos _).le (mul_nonneg r.pos.le (by positivity))

theorem small_err (hp : 4 ≤ p) {k : ℕ} (hk : p-2 ≤ k) (l : ℕ) :
    A^p * Real.exp (-η*R*((k:ℝ)+l)) ≤ a * ((1:ℝ)/2)^p * decay l := by
  have hA := r.base_pos
  have h₁ : (p:ℝ) ≤ 2*k := by exact_mod_cast (show p ≤ 2*k by omega)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_pos r.eta r.R_pos).le
  refine le_trans ?_ (r.small r.reset (show 1 ≤ p by omega) l)
  rw [mul_assoc (A^p),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem small_high (hj : 1 ≤ j) (l : ℕ) :
    A^j * Real.exp (-R*((j:ℝ)+l)) ≤ a * ((1:ℝ)/2)^j * decay l := by
  have ha := r.pos
  have h := r.power_le (Real.exp_pos _).le r.high l
  have h' := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ r.base)).trans h
  rw [mul_add,Real.exp_add,← mul_assoc,mul_comm (-R),Real.exp_nat_mul,
    mul_comm (-R),Real.exp_nat_mul]
  rw [neg_one_mul] at h'
  have hg := r.geometric (Real.exp_pos _).le r.high hj
  rw [neg_one_mul] at hg
  exact mul_le_mul hg h' (by positivity) (by positivity)

end Rates
end KLP.Telescope
