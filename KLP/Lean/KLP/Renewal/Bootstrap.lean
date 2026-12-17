import KLP.Renewal.Integrated

/-! The angular induction over all product lengths. -/

open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace KLP.Renewal

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Data for the scalar and the angular estimates at a fixed choice of step.
Here ang is the sum of the squared norms over displacement bins. -/
structure Bootstrap (s : Ω → Splitting ℂ V) (μ : Measure Ω) (o : Ω) (ang : ℕ → ℝ)
    (A B C ε : ℝ) : Prop where
  nonneg : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ ε
  small : C * ε * B * (8 * mass) ^ 2 ≤ 1/2
  bessel : ∀ n, ang n ≤ C ^ 2 * energy s μ n
  mean : MeanBounds s μ B
  normalized : ∀ k, (s o).omega k = 1
  gain : ∀ M : ℝ, 1 ≤ M → ∀ n : ℕ, (∀ m < n, ang m ≤ (M * decay m) ^ 2) →
    (∀ᵐ x ∂μ, PacketBounds (s x) A (ε*M) n) ∧ PacketBounds (s o) A (ε*M) n

def inductionCost (A B C : ℝ) := max 1 (2 * (C * A * B * (8 * mass)))

namespace Bootstrap
variable {s : Ω → Splitting ℂ V} {μ : Measure Ω} {o : Ω} {ang : ℕ → ℝ}
  {A B C ε : ℝ} (b : Bootstrap s μ o ang A B C ε)
include b

theorem absorb :
    C * packetCost A (ε * inductionCost A B C) * B * (8 * mass) ≤ inductionCost A B C := by
  set M := inductionCost A B C
  have hM : 1 ≤ M := le_max_left _ _
  have hc : 2 * (C * A * B * (8 * mass)) ≤ M := le_max_right _ _
  have hε := mul_le_mul_of_nonneg_right b.small (zero_le_one.trans hM)
  unfold packetCost
  linarith

theorem angular (n : ℕ) :
    ang n ≤ (inductionCost A B C * decay n) ^ 2 := by
  set M := inductionCost A B C
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨hA,hB,hC,hε⟩ := b.nonneg
  have hq := mul_nonneg hε (zero_le_one.trans hM)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨ht, _⟩ := b.gain M hM n ih
    refine (b.bessel n).trans ?_
    refine (mul_le_mul_of_nonneg_left (b.mean.energy_le hB hA hq ht) (sq_nonneg C)).trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀
    · have hmass := mass_pos
      have hd := decay_pos n
      have hpc := packetCost_nonneg hA hq
      positivity
    · exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right b.absorb (decay_nonneg n))

theorem bounded :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖((s o).T ^ n) (s o).f‖ ≤ K := by
  set M := inductionCost A B C
  have hM : 1 ≤ M := le_max_left _ _
  obtain ⟨hA,_,_,hε⟩ := b.nonneg
  have hq := mul_nonneg hε (zero_le_one.trans hM)
  refine ⟨packetCost A (ε*M) * mass, mul_nonneg (packetCost_nonneg hA hq) mass_pos.le, ?_⟩
  intro n
  exact (b.gain M hM n (fun m _ => b.angular m)).2.untilted_le hA hq b.normalized

end Bootstrap
end KLP.Renewal
