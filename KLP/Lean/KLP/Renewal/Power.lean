import KLP.Renewal.Expansion
import KLP.Renewal.Decay
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The two norm estimates that follow from the scalar expansion. -/
open Finset MeasureTheory
set_option autoImplicit false
noncomputable section
namespace KLP.Renewal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- In the application A contains the fixed cost of the reset terms,
whereas q is a small multiple of the induction constant. -/
structure PacketBounds (s : Splitting ℂ V) (A q : ℝ) (n : ℕ) : Prop where
  resets : ∀ l ≤ n, ‖s.F l‖ ≤ A * decay l
  high : ∀ j l : ℕ, 0 < j → j + l ≤ n →
    ‖s.G j (s.F l)‖ ≤ q * (decay j * decay l)

def packetCost (A q : ℝ) : ℝ := A + q * (8 * mass)

theorem packetCost_nonneg {A q : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q) :
    0 ≤ packetCost A q :=
  add_nonneg ha (mul_nonneg hq (mul_nonneg (by norm_num) mass_pos.le))

variable {A q : ℝ} {n : ℕ} {s : Splitting ℂ V}

theorem PacketBounds.packet_le (h : PacketBounds s A q n) (hq : 0 ≤ q)
    (k : ℕ) (hk : k ≤ n) : ‖s.packet k‖ ≤ packetCost A q * decay k := by
  have hzero :
      ∑ p ∈ antidiagonal k, (if p.1 = 0 then A * decay p.2 else 0) = A * decay k := by
    rw [sum_eq_single_of_mem (0,k) (by simp)]
    · simp
    · rintro ⟨a,b⟩ hab hne
      have hg : a+b=k := mem_antidiagonal.mp hab
      have ha : a ≠ 0 := by
        rintro rfl
        simp at hg
        exact hne (by rw [hg])
      simp [ha]
  calc
    _ ≤ ∑ p ∈ antidiagonal k, ‖s.G p.1 (s.F p.2)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ antidiagonal k,
        ((if p.1 = 0 then A * decay p.2 else 0) +
         q * (decay p.1 * decay p.2)) := by
      refine sum_le_sum fun p hp => ?_
      have hp' := (mem_antidiagonal.mp hp).trans_le hk
      by_cases hz : p.1 = 0
      · rw [ite_eq_left hz, hz, s.start]
        exact (h.resets _ (by omega)).trans
          (le_add_of_nonneg_right (mul_nonneg hq (mul_nonneg (decay_nonneg _) (decay_nonneg _))))
      · rw [ite_eq_right hz, zero_add]
        exact h.high _ _ (Nat.pos_of_ne_zero hz) hp'
    _ = A * decay k + q * ∑ p ∈ antidiagonal k, decay p.1 * decay p.2 := by
      rw [sum_add_distrib, hzero, mul_sum]
    _ ≤ A * decay k + q * ((8 * mass) * decay k) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (convolution_le k) hq) _
    _ = _ := by unfold packetCost; ring

theorem PacketBounds.power_le (h : PacketBounds s A q n) (hq : 0 ≤ q) :
    ‖(s.T ^ n) s.f‖ ≤ packetCost A q *
      ∑ p ∈ antidiagonal n, ‖s.omega p.1‖ * decay p.2 := by
  rw [s.expansion, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have hsum := mem_antidiagonal.mp hp
  rw [norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.packet_le hq _ (by omega)) (norm_nonneg _)

theorem PacketBounds.untilted_le (h : PacketBounds s A q n) (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hω : ∀ k, s.omega k = 1) : ‖(s.T ^ n) s.f‖ ≤ packetCost A q * mass := by
  apply (h.power_le hq).trans
  apply mul_le_mul_of_nonneg_left _ (packetCost_nonneg ha hq)
  simp_rw [hω, norm_one, one_mul]
  exact sum_antidiagonal_right_le n

end KLP.Renewal
