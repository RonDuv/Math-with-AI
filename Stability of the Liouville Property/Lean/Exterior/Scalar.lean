import Exterior.Ordinary
import Exterior.Arithmetic

/-! # A finite binary test from a finite polynomial detector -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Exterior.Detector

open Matrix Polynomial Module
open LiouvilleProblem.RankTest LiouvilleProblem.Bank

variable {N T : ℕ} (d : Detector N T)

def units := width d.k (Finset d.ι)
def factor := 100 * d.units
def horizon (B : ℕ) := d.factor * B^2
def tapeLength (B : ℕ) := d.horizon B + 6*B + 1

theorem units_pos : 0 < d.units := by
  unfold units width
  exact Nat.mul_pos finrank_pos Fintype.card_pos

theorem units_eq : (d.units : ℝ) = (finrank F d.k : ℝ) * Fintype.card (Finset d.ι) := by
  rw [units, width, Nat.cast_mul]

theorem factor_ge : 2 ≤ d.factor := by
  have := d.units_pos
  unfold factor
  omega

theorem horizon_ge (B : ℕ) : B^2 ≤ d.horizon B := by
  have := d.factor_ge
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem horizon_eq : (d.horizon (N^6) : ℝ) = 100 * d.units * ((N : ℝ)^6)^2 := by
  unfold horizon factor
  push_cast
  rfl

theorem tape_long (B : ℕ) : 4*B + d.horizon B ≤ d.tapeLength B := by
  unfold tapeLength
  omega

abbrev samplesOf (B : ℕ) := ↥(window d.k (Finset d.ι) (4*B))

def augmentedP (B : ℕ) := mixed d.lawP (d.samplesOf B) d.factor_ge
def augmentedQ (B : ℕ) := mixed d.lawQ (d.samplesOf B) d.factor_ge

/-- Ordinary steps and uniform binary shear steps, with the two laws on one alphabet. -/
def scalarTest (B : ℕ) (hB : 0 < B) : RankTest.Test where
  A := d.A ⊕ d.samplesOf B
  V := F × Tape d.k (Finset d.ι) (d.tapeLength B)
  finiteV := finite_register _
  g := step F (d.tapeLength B) d.gate_sq
  sq := step_sq F (d.tapeLength B) d.gate_sq
  v := tag F _
  v_ne := tag_ne F _
  P := (d.augmentedP B).val
  Q := (d.augmentedQ B).val
  posP := mixed_pos d.lawP _ d.factor_ge d.posP
  posQ := mixed_pos d.lawQ _ d.factor_ge d.posQ
  normP := (d.augmentedP B).norm
  normQ := (d.augmentedQ B).norm
  ratP := mixed_rat d.lawP _ d.factor_ge d.ratP
  ratQ := mixed_rat d.lawQ _ d.factor_ge d.ratQ
  leP := mixed_le d.lawP _ d.factor_ge d.lawQ d.leP
  leQ := mixed_le d.lawQ _ d.factor_ge d.lawP d.leQ
  L := d.horizon B
  posL := (pow_pos hB 2).trans_le (d.horizon_ge B)

theorem testP {B : ℕ} (hB : 0 < B) :
    (d.scalarTest B hB).r =
      1 + (d.augmentedP B).E (d.horizon B) (size d.gate) :=
  step_rank (d.augmentedP B) d.gate_sq d.gate_height (d.tape_long B)

theorem testQ {B : ℕ} (hB : 0 < B) :
    let t := d.scalarTest B hB
    RankTest.rank t.Q t.g t.v t.L =
      1 + (d.augmentedQ B).E (d.horizon B) (size d.gate) :=
  step_rank (d.augmentedQ B) d.gate_sq d.gate_height (d.tape_long B)

theorem test_small (ht : N^6 ≤ T) (hn : 16 ≤ N) (hB : 0 < N^6) :
    (N : ℝ)^3 * (d.scalarTest (N^6) hB).r ≤ d.horizon (N^6) := by
  have hu : 1 ≤ (d.units : ℝ) := by exact_mod_cast d.units_pos
  have hm := d.block_movement d.factor_ge ht (by omega : 0 < N)
  have hr := mean_upper d.lawP d.factor_ge d.gate_sq d.gate_height hB
  rw [d.horizon_eq]
  apply scalar_upper_math (by exact_mod_cast hn) hu (Nat.cast_nonneg _) d.units_eq _ hm
  rw [d.testP]
  rw [Nat.cast_pow] at hr
  exact add_le_add le_rfl hr

variable (d : Detector N ((N^6)^2))

theorem test_large (hn : 16 ≤ N) (hB : 0 < N^6) :
    let t := d.scalarTest (N^6) hB
    (d.horizon (N^6) : ℝ) ≤ ((2^23*N : ℕ) : ℝ) * RankTest.rank t.Q t.g t.v t.L := by
  have hu : 1 ≤ (d.units : ℝ) := by exact_mod_cast d.units_pos
  have hb : 16 ≤ N^6 := hn.trans (Nat.le_self_pow (by decide) N)
  have ht : 8 ≤ (N^6)^2 := (show 8 ≤ N^6 by omega).trans (Nat.le_self_pow (by decide) _)
  have hm := d.total_movement d.factor_ge ht (4*N^6)
  have hr := mean_lower d.lawQ d.factor_ge d.gate_sq d.gate_height rfl (by omega : 4 ≤ N^6)
  dsimp only
  rw [d.horizon_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_pow, Nat.cast_pow] at hm
  apply scalar_lower_math (by exact_mod_cast hn) hu (Nat.cast_nonneg _) d.units_eq _ hm
  rw [d.testQ]
  rw [Nat.cast_pow] at hr
  exact hr.trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num)) le_rfl)

/-- Full finite test before the final shortening step. The matrices are involutions,
the alphabet is finite, and both probability vectors have positive rational entries. -/
theorem scalar (d : Detector N ((N^6)^2)) (hN : 16 ≤ N) :
    ∃ t : RankTest.Test, N^12 ≤ t.L ∧
      (N : ℝ)^3 * t.r ≤ t.L ∧
      (t.L : ℝ) ≤ ((2^23*N : ℕ) : ℝ) * RankTest.rank t.Q t.g t.v t.L := by
  have hB := pow_pos (by omega : 0 < N) 6
  refine ⟨d.scalarTest (N^6) hB, ?_, d.test_small (Nat.le_self_pow (by decide) _) hN hB,
    d.test_large hN hB⟩
  rw [show N^12 = (N^6)^2 by ring]
  exact d.horizon_ge (N^6)

end LiouvilleProblem.Exterior.Detector
