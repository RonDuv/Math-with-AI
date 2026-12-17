import Problem
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A continuous Riemannian metric in a global chart

The coordinates live in the ordinary normed space `Vec n`. Its geometric
distance is constructed on a separate type of points, using exactly the
finite concatenations of `Problem.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace Lengths

/-- Pointwise data and a lower bound on lengths sufficient for properness. -/
structure ChartMetric (n : ℕ) where
  g : Vec n → Vec n → Vec n → ℝ
  sym : ∀ x, SymBil (g x)
  pos : ∀ x v, v ≠ 0 → 0 < g x v v
  cont : Continuous (fun p : Vec n × Vec n × Vec n => g p.1 p.2.1 p.2.2)
  C : ℝ
  C_pos : 0 < C
  growth : ∀ x v, ‖v‖ ≤ C * (1 + ‖x‖) * Real.sqrt (g x v v)

namespace ChartMetric
variable {n : ℕ} (M : ChartMetric n)

/-- A copy of the coordinates reserved for the metric induced by `M.g`. -/
@[ext] structure Point (_M : ChartMetric n) where
  coord : Vec n

def point (x : Vec n) : M.Point := ⟨x⟩

@[simp] theorem coord_point (x : Vec n) : (M.point x).coord = x := rfl

@[simp] theorem point_coord (x : M.Point) : M.point x.coord = x := rfl

/-- One chart, with connection chosen independently of the length construction. -/
def patch (conn : Vec n → Vec n → Vec n → Vec n) : Patch n M.Point where
  dom := univ
  place := M.point
  coord := Point.coord
  g := M.g
  conn := conn

def atlas (conn : Vec n → Vec n → Vec n → Vec n) (_ : ℕ) := M.patch conn

def speed (x v : Vec n) := Real.sqrt (M.g x v v)

theorem speed_nonneg (x v : Vec n) : 0 ≤ M.speed x v := Real.sqrt_nonneg _

@[simp] theorem speed_smul (x v : Vec n) (r : ℝ) :
    M.speed x (r • v) = |r| * M.speed x v := by
  have h : M.g x (r • v) (r • v) = r ^ 2 * M.g x v v := by
    rw [(M.sym x).2.2, (M.sym x).1 v (r • v), (M.sym x).2.2]
    simp only [smul_eq_mul, sq, mul_assoc]
  unfold speed
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

@[simp] theorem speed_zero (x : Vec n) : M.speed x 0 = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using M.speed_smul x 0 0

theorem continuous_speed : Continuous (fun p : Vec n × Vec n => M.speed p.1 p.2) :=
  (M.cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))).sqrt

theorem continuous_curve_speed {γ : ℝ → Vec n} (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun t => M.speed (γ t) (deriv γ t)) :=
  M.continuous_speed.comp (hγ.continuous.prodMk hγ.continuous_deriv_one)

def length (γ : ℝ → Vec n) := ∫ t in (0 : ℝ)..1, M.speed (γ t) (deriv γ t)

theorem length_nonneg (γ : ℝ → Vec n) : 0 ≤ M.length γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => M.speed_nonneg _ _

theorem arcLength_eq (conn : Vec n → Vec n → Vec n → Vec n) (γ : ℝ → Vec n) :
    arcLength (M.patch conn) γ = M.length γ := rfl

theorem arc_iff (conn : Vec n → Vec n → Vec n → Vec n) (x y : M.Point) (r : ℝ) :
    Arc (M.atlas conn) x y r ↔
      ∃ γ : ℝ → Vec n, ContDiff ℝ 1 γ ∧ M.point (γ 0) = x ∧ M.point (γ 1) = y ∧
        r = M.length γ := by
  constructor
  · rintro ⟨_, γ, hγ, _, hx, hy, hr⟩
    exact ⟨γ, hγ, hx, hy, hr⟩
  · rintro ⟨γ, hγ, hx, hy, hr⟩
    exact ⟨0, γ, hγ, fun _ _ => mem_univ _, hx, hy, hr⟩

theorem broken_curve {γ : ℝ → Vec n} (hγ : ContDiff ℝ 1 γ)
    (conn : Vec n → Vec n → Vec n → Vec n) :
    Broken (M.atlas conn) (M.point (γ 0)) (M.point (γ 1)) (M.length γ) := by
  have h := (M.arc_iff conn (M.point (γ 0)) (M.point (γ 1)) (M.length γ)).mpr
    ⟨γ, hγ, rfl, rfl, rfl⟩
  simpa only [zero_add] using Broken.step (.trivial _) h

theorem broken_conn {c d : Vec n → Vec n → Vec n → Vec n} {x y : M.Point} {r : ℝ}
    (h : Broken (M.atlas c) x y r) : Broken (M.atlas d) x y r := by
  induction h with
  | trivial => exact .trivial _
  | step _ ha ih => exact .step ih ((M.arc_iff d _ _ _).mpr ((M.arc_iff c _ _ _).mp ha))

theorem broken_nonneg {c : Vec n → Vec n → Vec n → Vec n} {x y : M.Point} {r : ℝ}
    (h : Broken (M.atlas c) x y r) : 0 ≤ r := by
  induction h with
  | trivial => exact le_rfl
  | step _ ha ih =>
    obtain ⟨γ, _, _, _, rfl⟩ := (M.arc_iff c _ _ _).mp ha
    exact add_nonneg ih (M.length_nonneg γ)

theorem broken_join {c : Vec n → Vec n → Vec n → Vec n} {x y z : M.Point} {r s : ℝ}
    (h : Broken (M.atlas c) x y r) (k : Broken (M.atlas c) y z s) :
    Broken (M.atlas c) x z (r + s) := by
  induction k with
  | trivial => simpa only [add_zero] using h
  | step _ ha ih =>
    rw [← add_assoc]
    exact .step ih ha

theorem length_reverse {γ : ℝ → Vec n} (hγ : ContDiff ℝ 1 γ) :
    M.length (γ ∘ fun t => 1 - t) = M.length γ := by
  have hd (t : ℝ) : deriv (γ ∘ fun t => 1 - t) t = (-1 : ℝ) • deriv γ (1 - t) :=
    ((hγ.differentiable one_ne_zero (1 - t)).hasDerivAt.scomp t
      ((hasDerivAt_id' t).const_sub 1)).deriv
  simp only [length, hd, Function.comp_apply, speed_smul, abs_neg, abs_one, one_mul]
  simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
    (a := 0) (b := 1) (fun u => M.speed (γ u) (deriv γ u)) 1

theorem broken_reverse {c : Vec n → Vec n → Vec n → Vec n} {x y : M.Point} {r : ℝ}
    (h : Broken (M.atlas c) x y r) : Broken (M.atlas c) y x r := by
  induction h with
  | trivial => exact .trivial _
  | step _ ha ih =>
    obtain ⟨γ, hγ, rfl, rfl, rfl⟩ := (M.arc_iff c _ _ _).mp ha
    have hr := M.broken_curve (hγ.comp (contDiff_const.sub contDiff_id)) c
      (γ := γ ∘ fun t => 1 - t)
    rw [M.length_reverse hγ, Function.comp_apply, Function.comp_apply, sub_zero, sub_self] at hr
    rw [add_comm]
    exact M.broken_join hr ih

def segment (x y : Vec n) (t : ℝ) : Vec n := x + t • (y - x)

theorem segment_smooth (x y : Vec n) : ContDiff ℝ 1 (segment x y) :=
  contDiff_const.add (contDiff_id.smul_const _)

@[simp] theorem segment_zero (x y : Vec n) : segment x y 0 = x := by simp [segment]

@[simp] theorem segment_one (x y : Vec n) : segment x y 1 = y := by simp [segment]

@[simp] theorem deriv_segment (x y : Vec n) (t : ℝ) :
    deriv (segment x y) t = y - x := by
  unfold segment
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (y - x)).const_add x).deriv

theorem broken_segment (x y : Vec n) (c : Vec n → Vec n → Vec n → Vec n) :
    Broken (M.atlas c) (M.point x) (M.point y) (M.length (segment x y)) := by
  simpa only [segment_zero, segment_one] using M.broken_curve (segment_smooth x y) c

def lengths (x y : M.Point) : Set ℝ := {r | Broken (M.atlas 0) x y r}

theorem lengths_nonempty (x y : M.Point) : (M.lengths x y).Nonempty :=
  ⟨_, M.broken_segment x.coord y.coord 0⟩

theorem lengths_bdd (x y : M.Point) : BddBelow (M.lengths x y) :=
  ⟨0, fun _ h => M.broken_nonneg h⟩

def rawDist (x y : M.Point) := sInf (M.lengths x y)

theorem rawDist_le {x y : M.Point} {r : ℝ} (h : Broken (M.atlas 0) x y r) :
    M.rawDist x y ≤ r := csInf_le (M.lengths_bdd x y) h

theorem le_rawDist {x y : M.Point} {r : ℝ}
    (h : ∀ s, Broken (M.atlas 0) x y s → r ≤ s) : r ≤ M.rawDist x y :=
  le_csInf (M.lengths_nonempty x y) h

theorem rawDist_self (x : M.Point) : M.rawDist x x = 0 :=
  le_antisymm (M.rawDist_le (.trivial _)) (M.le_rawDist fun _ h => M.broken_nonneg h)

theorem rawDist_comm (x y : M.Point) : M.rawDist x y = M.rawDist y x :=
  le_antisymm (M.le_rawDist fun _ h => M.rawDist_le (M.broken_reverse h))
    (M.le_rawDist fun _ h => M.rawDist_le (M.broken_reverse h))

theorem rawDist_triangle (x y z : M.Point) :
    M.rawDist x z ≤ M.rawDist x y + M.rawDist y z := by
  rw [← sub_le_iff_le_add]
  apply M.le_rawDist
  intro r hr
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply M.le_rawDist
  intro s hs
  rw [sub_le_iff_le_add, add_comm]
  exact M.rawDist_le (M.broken_join hr hs)


/-- A bound on coordinate displacement along an entire C¹ arc.
The integrating factor uses accumulated geometric length. -/
theorem length_growth {γ : ℝ → Vec n} (hγ : ContDiff ℝ 1 γ) :
    1 + ‖γ 0‖ + ‖γ 1 - γ 0‖ ≤ (1 + ‖γ 0‖) * Real.exp (M.C * M.length γ) := by
  let v := fun t => M.speed (γ t) (deriv γ t)
  have hv : Continuous v := M.continuous_curve_speed hγ
  have hder : Continuous (deriv γ) := hγ.continuous_deriv_one
  let A := fun t : ℝ => 1 + ‖γ 0‖ + ∫ u in (0 : ℝ)..t, ‖deriv γ u‖
  let S := fun t : ℝ => ∫ u in (0 : ℝ)..t, v u
  have coord_bound (t : ℝ) (ht : 0 ≤ t) : 1 + ‖γ 0‖ + ‖γ t - γ 0‖ ≤ A t := by
    refine add_le_add_right ?_ _
    rw [← intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hγ.differentiable one_ne_zero x) (hder.intervalIntegrable 0 t)]
    exact intervalIntegral.norm_integral_le_integral_norm ht
  have A' (t : ℝ) : HasDerivAt A ‖deriv γ t‖ t :=
    (intervalIntegral.integral_hasDerivAt_right (hder.norm.intervalIntegrable 0 t)
      (hder.norm.stronglyMeasurableAtFilter _ _) hder.norm.continuousAt).const_add _
  have S' (t : ℝ) : HasDerivAt S (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
  let Q := fun t => A t * Real.exp (-(M.C * S t))
  let q := fun t => (‖deriv γ t‖ - M.C * A t * v t) * Real.exp (-(M.C * S t))
  have Q' (t : ℝ) : HasDerivAt Q (q t) t := by
    convert (A' t).mul (((S' t).const_mul M.C).neg.exp) using 1
    dsimp [q]
    ring
  have hc : Continuous Q := continuous_iff_continuousAt.mpr fun t => (Q' t).continuousAt
  have hanti : AntitoneOn Q (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := q)
      (convex_Icc 0 1) hc.continuousOn (fun t _ => (Q' t).hasDerivWithinAt)
    intro t ht
    have ht₀ : 0 ≤ t := (interior_subset ht).1
    have htA : 1 + ‖γ t‖ ≤ A t := by
      linarith only [coord_bound t ht₀, norm_sub_norm_le (γ t) (γ 0)]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply sub_nonpos.mpr
    exact (M.growth (γ t) (deriv γ t)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htA M.C_pos.le)
        (M.speed_nonneg _ _))
  apply (coord_bound 1 zero_le_one).trans
  have hQ := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  apply (mul_inv_le_iff₀ (Real.exp_pos _)).mp
  simpa only [Q, A, S, v, length, intervalIntegral.integral_same, mul_zero, neg_zero,
    Real.exp_zero, Real.exp_neg, add_zero, inv_one, mul_one] using hQ

private theorem growth_join {x y z : Vec n} {r s : ℝ} (hs : 0 ≤ s)
    (hxy : 1 + ‖x‖ + ‖y - x‖ ≤ (1 + ‖x‖) * Real.exp (M.C * r))
    (hyz : 1 + ‖y‖ + ‖z - y‖ ≤ (1 + ‖y‖) * Real.exp (M.C * s)) :
    1 + ‖x‖ + ‖z - x‖ ≤ (1 + ‖x‖) * Real.exp (M.C * (r + s)) := by
  have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (z - y) (y - x)
  have hd : 0 ≤ 1 + ‖x‖ + ‖y - x‖ - (1 + ‖y‖) := by
    linarith only [norm_sub_norm_le y x]
  have he : 0 ≤ Real.exp (M.C * s) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg M.C_pos.le hs))
  rw [mul_add, Real.exp_add, ← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hxy (Real.exp_pos _).le)
  linarith only [mul_nonneg hd he, hyz, htri]

theorem broken_growth {c : Vec n → Vec n → Vec n → Vec n} {x y : M.Point} {r : ℝ}
    (h : Broken (M.atlas c) x y r) :
    1 + ‖x.coord‖ + ‖y.coord - x.coord‖ ≤ (1 + ‖x.coord‖) * Real.exp (M.C * r) := by
  induction h with
  | trivial => simp
  | step _ ha ih =>
    obtain ⟨γ, hγ, rfl, rfl, rfl⟩ := (M.arc_iff c _ _ _).mp ha
    exact M.growth_join (M.length_nonneg γ) ih (M.length_growth hγ)

theorem rawDist_growth (x y : M.Point) :
    1 + ‖x.coord‖ + ‖y.coord - x.coord‖ ≤
      (1 + ‖x.coord‖) * Real.exp (M.C * M.rawDist x y) := by
  let A := {r : ℝ | 1 + ‖x.coord‖ + ‖y.coord - x.coord‖ ≤
    (1 + ‖x.coord‖) * Real.exp (M.C * r)}
  have hA : IsClosed A := isClosed_le continuous_const
    (continuous_const.mul (continuous_const.mul continuous_id).rexp)
  have hsub : M.lengths x y ⊆ A := fun _ h => M.broken_growth h
  exact closure_minimal hsub hA (csInf_mem_closure (M.lengths_nonempty x y) (M.lengths_bdd x y))

theorem rawDist_eq_zero {x y : M.Point} (h : M.rawDist x y = 0) : x = y := by
  have hb := M.rawDist_growth x y
  rw [h, mul_zero, Real.exp_zero, mul_one] at hb
  apply Point.ext
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hb] :
    ‖y.coord - x.coord‖ ≤ 0))).symm

instance : MetricSpace M.Point where
  dist := M.rawDist
  dist_self := M.rawDist_self
  dist_comm := M.rawDist_comm
  dist_triangle := M.rawDist_triangle
  eq_of_dist_eq_zero := M.rawDist_eq_zero

theorem dist_eq (x y : M.Point) : dist x y = M.rawDist x y := rfl

theorem dist_growth (x y : M.Point) :
    1 + ‖x.coord‖ + ‖y.coord - x.coord‖ ≤
      (1 + ‖x.coord‖) * Real.exp (M.C * dist x y) := M.rawDist_growth x y

theorem induced (conn : Vec n → Vec n → Vec n → Vec n) : Induced (M.atlas conn) := by
  intro x y
  constructor
  · exact fun _ h => M.rawDist_le (M.broken_conn h)
  · intro ε hε
    obtain ⟨r, hr, hrε⟩ := exists_lt_of_csInf_lt (M.lengths_nonempty x y)
      (lt_add_of_pos_right _ hε)
    exact ⟨r, M.broken_conn hr, hrε⟩

end ChartMetric
end Lengths
end
