import Power.Support
import Lift.Energy

/-!
If a bounded function is fixed after two steps, its discrepancy from one-step
harmonicity changes sign under one step. Positive holding probability rules
out any nonzero bounded function with this property. Consequently dyadic
powers preserve the entire space of bounded harmonic functions.
-/

open scoped BigOperators
set_option autoImplicit false

namespace LiouvilleProblem

open Lift
noncomputable section
variable {G : Type} [Group G] {μ : G →₀ ℝ}

namespace Power

/-- One right step, acting on functions. -/
def step (μ : G →₀ ℝ) (f : G → ℝ) (x : G) := mean μ (fun s => f (x * s))

theorem step_square (μ : G →₀ ℝ) (f : G → ℝ) (x : G) :
    step (squareLaw μ) f x = step μ (step μ f) x := by
  simpa only [step, mean, mul_assoc] using squareLaw_sum μ (fun s => f (x * s))

theorem step_bounded (hμ : Admissible μ) {f : G → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : G) : |step μ f x| ≤ C := by
  apply abs_le.mpr
  constructor
  · calc
      -C = mean μ (fun _ => -C) := (mean_const hμ _).symm
      _ ≤ step μ f x := mean_mono hμ (fun s => (abs_le.mp (hC (x * s))).1)
  · calc
      step μ f x ≤ mean μ (fun _ => C) := mean_mono hμ (fun s => (abs_le.mp (hC (x * s))).2)
      _ = C := mean_const hμ _

/-- No bounded nonzero eigenfunction for eigenvalue `-1` under a lazy walk. -/
theorem neg_fixed_zero (hμ : Admissible μ) (h1 : 0 < μ 1)
    {u : G → ℝ} {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (hu : ∀ x, step μ u x = -u x) (x : G) : u x = 0 := by
  let S := Set.range (fun y => (u y) ^ 2)
  have hb : BddAbove S := by
    refine ⟨B ^ 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  have hle (y : G) : (u y) ^ 2 ≤ sSup S := le_csSup hb ⟨y, rfl⟩
  have hp : 0 < 1 + 4 * μ 1 := by positivity
  have hm : sSup S ≤ sSup S / (1 + 4 * μ 1) := by
    apply csSup_le (show S.Nonempty from ⟨(u 1) ^ 2, 1, rfl⟩)
    rintro _ ⟨y, rfl⟩
    apply (le_div_iff₀ hp).mpr
    have hv := atom_variance_le hμ 1 (Finsupp.mem_support_iff.mpr h1.ne') (fun s => u (y * s))
    have hy : mean μ (fun s => u (y * s)) = -u y := hu y
    rw [mul_one, hy] at hv
    have htop : mean μ (fun s => (u (y * s)) ^ 2) ≤ sSup S :=
      (mean_mono hμ (g := fun _ => sSup S) (fun s => hle (y * s))).trans_eq
        (mean_const hμ _)
    linarith only [hv, htop]
  have hzero : sSup S ≤ 0 := by
    by_contra! h
    linarith only [(le_div_iff₀ hp).mp hm, mul_pos h1 h]
  exact sq_eq_zero_iff.mp (le_antisymm ((hle x).trans hzero) (sq_nonneg _))

end Power

open Power

/-- A bounded function fixed by two steps of a lazy walk is fixed by one. -/
theorem harmonic_of_squareLaw (hμ : Admissible μ) (h1 : 0 < μ 1)
    (f : G → ℝ) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf : ∀ x, f x = ∑ s ∈ (squareLaw μ).support, squareLaw μ s * f (x * s)) (x : G) :
    f x = ∑ s ∈ μ.support, μ s * f (x * s) := by
  obtain ⟨C, hC⟩ := hb
  let u := fun y => f y - step μ f y
  have hB (y : G) : |u y| ≤ C + C :=
    (abs_sub _ _).trans (add_le_add (hC y) (step_bounded hμ hC y))
  have hu (y : G) : step μ u y = -u y := by
    have hyy : f y = step μ (step μ f) y := (hf y).trans (step_square μ f y)
    change mean μ (fun s => f (y * s) - step μ f (y * s)) = -(f y - step μ f y)
    rw [mean_sub]
    change step μ f y - step μ (step μ f) y = _
    rw [← hyy, neg_sub]
  exact sub_eq_zero.mp (neg_fixed_zero hμ h1 hB hu x)

/-- A finite sequence of dyadic squarings preserves bounded harmonic functions
in both directions. -/
theorem harmonic_iff_dyadicLaw (hμ : Admissible μ) (h1 : 0 < μ 1)
    (f : G → ℝ) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) (n : ℕ) :
    (∀ x, f x = ∑ s ∈ μ.support, μ s * f (x * s)) ↔
    (∀ x, f x = ∑ s ∈ (dyadicLaw μ n).support, dyadicLaw μ n s * f (x * s)) := by
  refine ⟨fun hf => harmonic_dyadicLaw μ f hf n, ?_⟩
  induction n with
  | zero => exact id
  | succ n ih =>
    obtain ⟨hn, hn1⟩ := admissible_dyadicLaw hμ h1 n
    exact fun hf => ih (harmonic_of_squareLaw hn hn1 f hb hf)

theorem liouville_dyadicLaw (hμ : Admissible μ) (h1 : 0 < μ 1)
    (hL : Liouville μ) (n : ℕ) : Liouville (dyadicLaw μ n) :=
  fun f hb hf => hL f hb ((harmonic_iff_dyadicLaw hμ h1 f hb n).mpr hf)

end
end LiouvilleProblem
