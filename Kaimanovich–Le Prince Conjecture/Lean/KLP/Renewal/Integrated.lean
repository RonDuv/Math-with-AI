import KLP.Renewal.Power
import Mathlib.Tactic.FieldSimp

/-! A weighted square estimate and the bootstrap in the Fourier (tilt) variable. -/
open Finset MeasureTheory
set_option autoImplicit false
noncomputable section
namespace KLP.Renewal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite-sum L² estimate. Using positive weights keeps all integrability
obligations scalar, even for the norm of a Hilbert-valued transfer. -/
theorem integral_sq_le_of_sum_le (S : Finset ι) (a : ι → ℝ) (g : ι → Ω → ℝ)
    {f : Ω → ℝ} {C B : ℝ} (ha : ∀ i ∈ S, 0 < a i)
    (hg : ∀ i ∈ S, Integrable (fun x => g i x ^ 2) μ)
    (hB : ∀ i ∈ S, ∫ x, g i x ^ 2 ∂μ ≤ (B * a i)^2)
    (hf : Integrable (fun x => f x ^ 2) μ)
    (h : ∀ᵐ x ∂μ, |f x| ≤ C * ∑ i ∈ S, g i x) :
    ∫ x, f x ^ 2 ∂μ ≤ (C * B * ∑ i ∈ S, a i)^2 := by
  have hsum : 0 ≤ ∑ i ∈ S, a i := sum_nonneg fun i hi => (ha i hi).le
  have hi : ∀ i ∈ S, Integrable (fun x => g i x ^ 2 / a i) μ :=
    fun i hsi => (hg i hsi).div_const _
  calc
    _ ≤ ∫ x, (C^2 * (∑ i ∈ S, a i)) * (∑ i ∈ S, g i x ^ 2 / a i) ∂μ := by
      refine integral_mono_ae hf ((integrable_finsetSum S hi).const_mul _) ?_
      filter_upwards [h] with x hx
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs, mul_pow] at hsq
      apply hsq.trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun i hi => (ha i hi).le
      · exact fun i hi => div_nonneg (sq_nonneg _) (ha i hi).le
      · intro i hsi
        rw [mul_div_cancel₀ _ (ha i hsi).ne']
    _ ≤ (C^2 * (∑ i ∈ S, a i)) * (∑ i ∈ S, B^2 * a i) := by
      rw [integral_const_mul, integral_finsetSum S hi]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hsum)
      refine sum_le_sum fun i hsi => ?_
      rw [integral_div, div_le_iff₀ (ha i hsi)]
      exact (hB i hsi).trans_eq (by ring)
    _ = _ := by rw [← mul_sum]; ring


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Tilt average of the squared norm of the n-step density in the lifted model. -/
def energy (s : Ω → Splitting ℂ V) (μ : Measure Ω) (n : ℕ) : ℝ :=
  ∫ x, ‖((s x).T ^ n) (s x).f‖ ^ 2 ∂μ

/-- Data independent of the induction at a particular time. -/
structure MeanBounds (s : Ω → Splitting ℂ V) (μ : Measure Ω) (B : ℝ) : Prop where
  scalar_int : ∀ k, Integrable (fun x => ‖(s x).omega k‖ ^ 2) μ
  scalar_le : ∀ k, ∫ x, ‖(s x).omega k‖ ^ 2 ∂μ ≤ (B * decay k)^2
  vector_int : ∀ n : ℕ, Integrable (fun x => ‖((s x).T ^ n) (s x).f‖ ^ 2) μ

theorem MeanBounds.energy_le {s : Ω → Splitting ℂ V} {B A q : ℝ} {n : ℕ}
    (h : MeanBounds s μ B) (hb : 0 ≤ B) (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hpack : ∀ᵐ x ∂μ, PacketBounds (s x) A q n) :
    energy s μ n ≤ (packetCost A q * B * (8 * mass * decay n)) ^ 2 := by
  have hw : 0 ≤ packetCost A q * B := mul_nonneg (packetCost_nonneg ha hq) hb
  have hd (i : ℕ × ℕ) : 0 < decay i.1 * decay i.2 := mul_pos (decay_pos _) (decay_pos _)
  refine le_trans (b := (packetCost A q * B *
      ∑ p ∈ antidiagonal n, decay p.1 * decay p.2)^2) ?_
    (pow_le_pow_left₀ (mul_nonneg hw (sum_nonneg fun i _ => (hd i).le))
      (mul_le_mul_of_nonneg_left (convolution_le n) hw) 2)
  refine integral_sq_le_of_sum_le (antidiagonal n) (fun p => decay p.1 * decay p.2)
    (fun p x => ‖(s x).omega p.1‖ * decay p.2) (fun i _ => hd i)
    ?_ ?_ (h.vector_int n) ?_
  · intro i _
    simp_rw [mul_pow]
    exact (h.scalar_int i.1).mul_const _
  · intro i _
    simp_rw [mul_pow, integral_mul_const]
    have h1 := mul_le_mul_of_nonneg_right (h.scalar_le i.1) (sq_nonneg (decay i.2))
    exact h1.trans_eq (by ring)
  · filter_upwards [hpack] with x hx
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hx.power_le hq

end KLP.Renewal
