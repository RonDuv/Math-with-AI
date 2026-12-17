import Boundary.Bridge
import Witness.Energy

/-!
# The two-start experiment written in terms of the law on the group

All the quantities before the limit use only finite sums. Multiplication
by an involution on the left exchanges the two starting points.
-/

open scoped BigOperators Topology
open Filter
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Posterior
open Bank Boundary

variable {G : Type} [Group G] (ρ : G →₀ ℝ)

def mean (f : G → ℝ) (x : G) : ℝ := ∑ y ∈ ρ.support, ρ y * f (x*y)

def heat (n : ℕ) (f : G → ℝ) : G → ℝ := (mean ρ)^[n] f

def kernel (n : ℕ) (x z : G) : ℝ := heat ρ n (fun y => bit (y = z)) x

def statistic (w : G) (n : ℕ) (z : G) : ℝ :=
  (kernel ρ n 1 z - kernel ρ n w z) / (kernel ρ n 1 z + kernel ρ n w z)

def test (w : G) (n : ℕ) : G → ℝ := heat ρ n (statistic ρ w n)

variable {A : Type} [Fintype A] (P : Law A) (s : A → G)

theorem heat_pushed (hp : ∀ i, 0 < P.val i) (n : ℕ) (f : G → ℝ) :
    heat (pushed s P) n f = walk P s n f := by
  have hs : mean (pushed s P) = step P s := by
    funext u x
    exact pushed_sum _ _ hp fun y => u (x*y)
  unfold heat
  rw [hs]
  induction n with
  | zero => exact (funext (walk_zero P s f)).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact (funext (walk_succ P s n f)).symm

theorem test_pushed (hp : ∀ i, 0 < P.val i) (w : G) (n : ℕ) :
    test (pushed s P) w n = walk P s n (score P s 1 w n) := by
  rw [test, heat_pushed P s hp]
  apply congrArg (walk P s n)
  funext z
  simp only [statistic, kernel, heat_pushed P s hp]
  rfl

theorem score_odd {w : G} (hw : w*w = 1) (n : ℕ) (x : G) :
    score P s 1 w n (w*x) = -score P s 1 w n x := by
  have h (y : G) : w * (w*y) = y := by rw [← mul_assoc, hw, one_mul]
  have h₁ : transition P s n 1 (w*x) = transition P s n w x := by
    unfold transition mass Law.prob
    apply P.congr
    intro l _
    have e : 1 * endpoint s l = w*x ↔ w * endpoint s l = x := by
      rw [one_mul]
      constructor
      · intro he
        rw [he, h]
      · intro he
        rw [← he, h]
    exact congrArg bit (propext e)
  have h₂ : transition P s n w (w*x) = transition P s n 1 x := by
    simp only [transition, mass, Law.prob, mul_right_inj, one_mul]
  unfold score
  rw [h₁, h₂, add_comm, ← neg_div, neg_sub]

theorem test_odd (hp : ∀ i, 0 < P.val i) {w : G} (hw : w*w = 1) (n : ℕ) (x : G) :
    test (pushed s P) w n (w*x) = -test (pushed s P) w n x := by
  rw [test_pushed P s hp]
  simp only [walk, mul_assoc, score_odd P s hw]
  simpa only [neg_one_mul] using P.mul n (-1) (fun l => score P s 1 w n (x * endpoint s l))

/-- The limit is determined by the law and w. If any bounded harmonic
function distinguishes the starts, the limit is positive at the identity. -/
theorem test_limit (hp : ∀ i, 0 < P.val i)
    (hgen : Subgroup.closure (Set.range s) = ⊤) (hs : ∀ i, s i * s i = 1)
    {i : A} (hid : s i = 1) {w : G} (hw : w*w = 1) :
    ∃ F : G → ℝ, (∀ x, Tendsto (fun n => test (pushed s P) w n x) atTop (𝓝 (F x))) ∧
      (∀ x, |F x| ≤ 1) ∧
      (∀ x, F x = ∑ y ∈ (pushed s P).support, pushed s P y * F (x*y)) ∧
      (∀ x, F (w*x) = -F x) ∧
      ((∃ h : G → ℝ, (∃ C : ℝ, ∀ y, |h y| ≤ C) ∧ Harmonic P s h ∧ h 1 ≠ h w) → 0 < F 1) := by
  have hi (j : A) : ∃ k, s k = (s j)⁻¹ := ⟨j, (inv_eq_of_mul_eq_one_left (hs _)).symm⟩
  obtain ⟨F,hF,hb,hh⟩ := score_limit P s 1 w hp hgen hi hid
  have ht (x : G) : Tendsto (fun n => test (pushed s P) w n x) atTop (𝓝 (F x)) := by
    simpa only [test_pushed P s hp] using hF x
  have ho (x : G) : F (w*x) = -F x := by
    apply tendsto_nhds_unique (ht _)
    simpa only [test_odd P s hp hw] using (ht x).neg
  refine ⟨F, ht, hb, (harmonic_pushed_iff s P hp F).2 hh, ho, ?_⟩
  rintro ⟨h,⟨C,hC⟩,hh',hne⟩
  obtain ⟨ε,hε,he⟩ := separated P s 1 w hC hh' hne
  have hd : ε ≤ F 1 - F w := ge_of_tendsto ((hF 1).sub (hF w)) (Eventually.of_forall he)
  have h1 := ho 1
  rw [mul_one] at h1
  linarith only [hd, h1, hε]

end LiouvilleProblem.Posterior

