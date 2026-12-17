import KLP.Endpoint.Measure

/-! Application of the common averaging measure to the precise forward action on flags. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace KLP.Endpoint

variable {d : ℕ} {Γ : Subgroup (G d)} {S : Finset (G d)} {p : G d → ℝ≥0∞}
variable {m : BorelMeasure (Flags d)} {μ : ℕ → BorelMeasure (Flags d)}
variable {B : ℝ≥0∞ → ℝ≥0∞}

local instance (d : ℕ) : MeasurableSpace (Flags d) := borel _

theorem pulled_borel (g : G d) {A : Set (Flags d)} (hA : isBorel A) :
    isBorel (pulled g A) :=
  (continuous_const_smul (T := Flags d) g).borel_measurable hA

theorem weight_ne_top (hp : (∑ g ∈ S, p g) = 1) {g : G d} (hg : g ∈ S) : p g ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((Finset.single_le_sum (f := p) (fun _ _ => zero_le) hg).trans_eq hp)

/-- A finite weighted sum of pushforwards under the left action. -/
def step (S : Finset (G d)) (p : G d → ℝ≥0∞) (ν : BorelMeasure (Flags d)) :
    BorelMeasure (Flags d) :=
  ∑ g ∈ S, p g • ν.map (fun x : Flags d => g • x)

theorem step_apply (ν : BorelMeasure (Flags d)) {A : Set (Flags d)} (hA : isBorel A) :
    step S p ν A = ∑ g ∈ S, p g * ν (pulled g A) := by
  rw [step, sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_const_smul (T := Flags d) g).borel_measurable hA]
  rfl

/-- The recurrence is stated on exactly the Borel sets from `Problem.lean`. -/
def Forward (S : Finset (G d)) (p : G d → ℝ≥0∞)
    (μ : ℕ → BorelMeasure (Flags d)) : Prop :=
  ∀ n A, isBorel A → μ (n + 1) A = ∑ g ∈ S, p g * μ n (pulled g A)

/-- Canonical sequence of iterates from an arbitrary initial measure. -/
def orbit (S : Finset (G d)) (p : G d → ℝ≥0∞) (m : BorelMeasure (Flags d)) :
    ℕ → BorelMeasure (Flags d)
  | 0 => m
  | n + 1 => step S p (orbit S p m n)

theorem orbit_forward (S : Finset (G d)) (p : G d → ℝ≥0∞) (m : BorelMeasure (Flags d)) :
    Forward S p (orbit S p m) :=
  fun _ _ hA => step_apply _ hA

theorem Forward.univ (hf : Forward S p μ) (hp : (∑ g ∈ S, p g) = 1)
    (h₀ : μ 0 Set.univ = 1) : ∀ n, μ n Set.univ = 1 := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [hf n _ MeasurableSet.univ]
    simpa only [pulled, Set.preimage_univ, ih, mul_one] using hp

theorem Forward.stationary (hf : Forward S p μ) (hp : (∑ g ∈ S, p g) = 1)
    (h₀ : μ 0 Set.univ = 1) (h : Controls m μ B) :
    Stationary S p h.measure := by
  have hμ := hf.univ hp h₀
  refine ⟨h.measure_univ hμ, fun A hA => ?_⟩
  rw [h.measure_apply hA, ← mean_shift (fun n => μ n A)
    (fun n => (measure_mono (Set.subset_univ A)).trans_eq (hμ n))]
  simp only [hf _ A hA, mean_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [h.measure_apply (pulled_borel g hA), mean_mul _ (weight_ne_top hp hg)]

theorem not_singular_of_control (h : Controls m μ B) (hμ : ∀ n, μ n Set.univ = 1) :
    ¬ Singular h.measure m := by
  rintro ⟨E, hE, hEc, hmE⟩
  have hνE := h.measure_bound hE
  rw [hmE, h.zero, nonpos_iff_eq_zero] at hνE
  have heq := measure_add_measure_compl (μ := h.measure) hE
  rw [hEc, hνE, zero_add, h.measure_univ hμ] at heq
  exact zero_ne_one heq

/-- Reduction of the literal negative answer to a common absolute continuity estimate. -/
theorem negative_of_control (hd : 3 ≤ d) (hΓ : Lattice Γ) (hLaw : Law Γ S p)
    (hm : SmoothReference m) (hf : Forward S p μ) (h₀ : μ 0 Set.univ = 1)
    (h : Controls m μ B) : ¬ Question := by
  intro hQ
  apply not_singular_of_control h (hf.univ hLaw.2.1 h₀)
  exact hQ d hd Γ hΓ S p hLaw _ m (hf.stationary hLaw.2.1 h₀ h) hm

end KLP.Endpoint
