import KLP.Kernel.Pair
import KLP.Kernel.ShellLip
import KLP.Kernel.Offsets
import KLP.Kernel.RegularCutoffs

/-! Uniform joint control before summing the target representatives. -/

open KLP.Haar KLP.Shell KLP.Exterior Set
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {Γ : Subgroup (G 7)} {A B D R L : ℝ} {τ : positive 7 →* ℂ}
  {K : Set (G 7)} {w : Walk Γ R L}

def phaseRate (A : ℝ) := max 1 (A * profileRate 2)

theorem phaseRate_one (A : ℝ) : 1 ≤ phaseRate A := le_max_left _ _

theorem phase_pair (hτ : UnitPhase τ A) (hA : 0 ≤ A)
    (p : positive 7) {u v : positive 7} (hu : inc u.val ≤ 1) (hv : inc v.val ≤ 1) :
    PairEst (phaseRate A) 1 (inc u.val + inc v.val) (τ p) (τ (u*p*v)) := by
  constructor
  · rw [hτ.unit, mul_one]; exact phaseRate_one _
  · rw [hτ.unit, mul_one]; exact phaseRate_one _
  rw [mul_one]
  refine (hτ.lip _ _).trans ((mul_le_mul_of_nonneg_left (weight_move hu hv p) hA).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg (inc_nonneg _) (inc_nonneg _))

def walkRate (A B : ℝ) := max (shellRate A B) ((12 + bumpRate) * shellRate A B * B)

theorem walkRate_nonneg (hA : 0 ≤ A) (B : ℝ) : 0 ≤ walkRate A B :=
  le_max_of_le_left (shellRate_nonneg hA B)

theorem walk_pair (h : OffsetBounds K B) (hw : Bounds w A)
    {x x' b b' : G 7} (hx : x ∈ K) (hx' : x' ∈ K) (hb : b ∈ K) (hb' : b' ∈ K)
    (p : positive 7) {u v : positive 7} (hu : inc u.val ≤ 1) (hv : inc v.val ≤ 1) :
    PairEst (walkRate A B) (damped R L p)
      (‖flat x' - flat x‖ + inc u.val + inc v.val + ‖flat b' - flat b‖)
      (w.p (x * p.val * b⁻¹) : ℂ) (w.p (x' * (u*p*v).val * b'⁻¹) : ℂ) := by
  have h0 := zero_le_one.trans h.one_le
  have h1 := h.close x hx b hb p
  have h2 := h.move x' hx' b' hb' hu hv p
  have hd : shellRate A B * damped R L p ≤ walkRate A B * damped R L p :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (damped_nonneg _ _ _)
  constructor
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.p_nonneg _)]
    exact (walk_bound hw h0 h1).trans hd
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.p_nonneg _)]
    exact (walk_bound hw h0 h2).trans hd
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hp := h.diff x hx b hb x' hx' b' hb' hu hv p
  have hm := damped_nonneg R L p
  have ht := shellRate_nonneg hw.pos.le B
  have hbr := bumpRate_nonneg
  refine (walk_diff hw h0 h2 h1).trans ((mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ (12 + bumpRate) * shellRate A B * damped R L p)).trans ?_)
  rw [← mul_assoc, mul_right_comm _ (damped _ _ _) B]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)
    (by have := inc_nonneg u.val; have := inc_nonneg v.val; positivity)

variable [DiscreteTopology Γ] [CompactSpace (Z Γ)]

def atom (C : Cutoffs Γ) (τ : positive 7 →* ℂ) (w : Walk Γ R L)
    (x : G 7) (p : positive 7) (b : G 7) : ℂ :=
  (w.p (x * p.val * b⁻¹) : ℂ) * (τ p * (C.ξ b : ℂ))

variable {C : Cutoffs Γ}

theorem atom_support (C : Cutoffs Γ) (τ : positive 7 →* ℂ) (w : Walk Γ R L)
    (x : G 7) (p : positive 7) :
    Function.support (atom C τ w x p) ⊆ tsupport C.ξ := by
  intro b hb
  exact subset_tsupport _ fun he => hb (by simp [atom, he])

theorem atom_shell (h : OffsetBounds K B) {x b : G 7} (hx : x ∈ K) (hb : b ∈ K)
    {p : positive 7} (h0 : atom C τ w x p b ≠ 0) :
    ‖kappa p.val - center R‖ ≤ L+B :=
  shell_of_close (w := w) (g := x*p.val*b⁻¹)
    (fun he => h0 (by simp [atom, he])) (h.close x hx b hb p)

def atomRate (A B D : ℝ) := 2 * walkRate A B * (2 * phaseRate A * D)

theorem atom_pair (h : OffsetBounds K B) (hw : Bounds w A)
    (hτ : UnitPhase τ A) {x x' b b' : G 7}
    (hx : x ∈ K) (hx' : x' ∈ K) (hb : b ∈ K) (hb' : b' ∈ K)
    (hξ : PairEst D 1 ‖flat b' - flat b‖ (C.ξ b : ℂ) (C.ξ b' : ℂ))
    (p : positive 7) {u v : positive 7} (hu : inc u.val ≤ 1) (hv : inc v.val ≤ 1) :
    PairEst (atomRate A B D) (damped R L p)
      (‖flat x' - flat x‖ + inc u.val + inc v.val + ‖flat b' - flat b‖)
      (atom C τ w x p b) (atom C τ w x' (u*p*v) b') := by
  have hp := phase_pair hτ hw.pos.le p hu hv
  have h1 := inc_nonneg u.val
  have h2 := inc_nonneg v.val
  have h3 := norm_nonneg (flat x' - flat x)
  have h4 := norm_nonneg (flat b' - flat b)
  exact (walk_pair h hw hx hx' hb hb' p hu hv).mul_right
    ((hp.enlarge (by linarith)).mul_right (hξ.enlarge (by linarith)))

end KLP.Kernel
