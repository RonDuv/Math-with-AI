import DoubleWeight.Harmonic

/-!
Doubling the mass of one existing involution suffices to test arbitrary
positive increases of its mass. A small increase can be realized as a
doubling on the product with a two-element group. For larger changes we
apply this construction finitely many times, allowing for each normalization.
-/

set_option autoImplicit false

namespace LiouvilleProblem
namespace DoubleWeight

open Reduction

variable {G : Type} {μ : G →₀ ℝ} {c : G} {w : ℝ}

/-- The second increment is measured in units of the already normalized law. -/
theorem boost_twice (μ : G →₀ ℝ) (c : G) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    boost (boost μ c x) c (y / (1+x)) = boost μ c (x+y) := by
  classical
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + (x + y) := by linarith
  have he : 1 + y / (1+x) = (1+(x+y))/(1+x) := by
    field_simp
    ring
  ext s
  simp only [boost, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
    Finsupp.single_apply, he]
  split <;> field_simp <;> ring

variable [Group G]

/-- Split off precisely `w` units of the existing mass at `c` and double
that part at `(c,1)`. Projecting cancels the auxiliary bit. -/
theorem small_boost (h : DoublingStability) (hμ : Admissible μ) (h1 : 0 < μ 1)
    (hne : c ≠ 1) (hc : c⁻¹ = c) (hp : 0 < μ c) (hw : 0 < w) (hw' : w < μ c)
    (hL : Liouville μ) : Liouville (boost μ c w) := by
  let a := w / μ c
  have ha : 0 < a := div_pos hw hp
  have ha' : a < 1 := (div_lt_one hp).mpr hw'
  have hmass : productLaw μ a (c,1) = w := by
    rw [productLaw_one]
    exact mul_div_cancel₀ w hp.ne'
  have hhold : 0 < productLaw μ a 1 := by
    change 0 < productLaw μ a (1,1)
    rw [productLaw_one]
    exact mul_pos h1 ha
  have hne' : (c,1) ≠ (1 : G × Bit) := fun e => hne (congrArg Prod.fst e)
  have hc' : ((c,1) : G × Bit)⁻¹ = (c,1) := by rw [Prod.inv_mk, hc, inv_one]
  have hlift := h (G × Bit) (productLaw μ a) (c,1)
    (admissible_productLaw hμ h1 ha ha') hhold hne' hc' (hmass.symm ▸ hw)
    (liouville_productLaw hμ hL ha ha')
  rw [hmass] at hlift
  exact liouville_of_boost_productLaw ha ha' hlift

/-- The total size of the change is tracked before normalization. -/
theorem multiple_boost (h : DoublingStability) (hμ : Admissible μ) (h1 : 0 < μ 1)
    (hne : c ≠ 1) (hc : c⁻¹ = c) (hp : 0 < μ c) (hw : 0 < w) (hw' : w < μ c)
    (hL : Liouville μ) (n : ℕ) : Liouville (boost μ c ((n : ℝ) * w)) := by
  induction n with
  | zero => simpa [boost] using hL
  | succ n ih =>
    have hd : 0 ≤ (n : ℝ) * w := mul_nonneg (Nat.cast_nonneg n) hw.le
    have hd' : 0 < 1 + (n : ℝ) * w := by linarith
    rw [Nat.cast_succ, add_mul, one_mul, ← boost_twice μ c hd hw.le]
    apply small_boost h (admissible_boost hμ hc hd) (boost_pos hd _ h1) hne hc
      (boost_pos hd _ hp) (div_pos hw hd') _ ih
    simp only [boost, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
      Finsupp.single_eq_same, ← div_eq_inv_mul]
    exact (div_lt_div_iff_of_pos_right hd').mpr (by linarith)

end DoubleWeight

/-- It suffices to double one existing weight, even though the requested
increase can be any positive real number. -/
theorem involution_of_doubling (h : DoublingStability) : InvolutionStability := by
  intro G _ μ c w hμ h1 hne hc hp hw hL
  obtain ⟨n, hn⟩ := exists_nat_gt (w / μ c)
  have hn' : 0 < (n : ℝ) := (div_pos hw hp).trans hn
  have hsmall : w / (n : ℝ) < μ c := by
    rw [div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hp).mp hn
  have hfinal := DoubleWeight.multiple_boost h hμ h1 hne hc hp
    (div_pos hw hn') hsmall hL n
  rwa [mul_div_cancel₀ w hn'.ne'] at hfinal

end LiouvilleProblem
