import KLP.Haar.Action
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Prefix weights on the positive triangular group. Index i in Fin (d - 1)
denotes the prefix of length i + 1. -/

open Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace KLP.Haar

abbrev Weight (d : ℕ) := Fin (d - 1) → ℝ
abbrev Root (d : ℕ) := {ij : Fin d × Fin d // ij.1 < ij.2}
abbrev NCoords (d : ℕ) := Root d → ℝ

variable {d : ℕ}

/-- Extend the d−1 prefix weights with zero at both endpoints. -/
def extendWeight (t : Weight d) : ℕ → ℝ
  | 0 => 0
  | i + 1 => if h : i < d - 1 then t ⟨i, h⟩ else 0

@[simp] theorem extendWeight_zero (t : Weight d) : extendWeight t 0 = 0 := rfl

@[simp] theorem extendWeight_end (t : Weight d) : extendWeight t d = 0 := by
  cases d with
  | zero => rfl
  | succ n => simp [extendWeight]

@[simp] theorem extendWeight_interior (t : Weight d) (i : Fin (d - 1)) :
    extendWeight t (i.val + 1) = t i := by simp [extendWeight, i.isLt]

/-- The logarithm of the diagonal entry with the given index. -/
def height (t : Weight d) (i : Fin d) : ℝ :=
  extendWeight t (i.val + 1) - extendWeight t i.val

def prefixSum (v : Fin d → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if h : j < d then v ⟨j, h⟩ else 0

theorem prefix_succ (v : Fin d → ℝ) (i : Fin d) :
    prefixSum v (i.val + 1) = prefixSum v i.val + v i := by
  simp only [prefixSum, Finset.sum_range_succ, dite_eq_left i.isLt]

theorem prefix_full (v : Fin d → ℝ) : prefixSum v d = ∑ i, v i :=
  (Finset.sum_fin_eq_sum_range v).symm

theorem prefix_height (t : Weight d) (n : ℕ) (hn : n ≤ d) :
    prefixSum (height t) n = extendWeight t n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefix_succ (height t) (⟨n, hn⟩ : Fin d), height, ih (Nat.le_of_succ_le hn)]
    rw [add_comm, sub_add_cancel]

@[simp] theorem sum_height (t : Weight d) : ∑ i, height t i = 0 := by
  rw [← prefix_full, prefix_height t d le_rfl, extendWeight_end]

theorem continuous_extendWeight (d n : ℕ) : Continuous (fun t : Weight d => extendWeight t n) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    by_cases h : n < d - 1
    · simp only [extendWeight, dite_eq_left h]
      exact continuous_apply _
    · simp only [extendWeight, dite_eq_right h]
      exact continuous_const

theorem continuous_height (i : Fin d) : Continuous (fun t : Weight d => height t i) :=
  (continuous_extendWeight d _).sub (continuous_extendWeight d _)

theorem height_add (s t : Weight d) (i : Fin d) :
    height (s + t) i = height s i + height t i := by
  have he (n : ℕ) : extendWeight (s + t) n = extendWeight s n + extendWeight t n := by
    cases n with
    | zero => simp
    | succ n => by_cases h : n < d - 1 <;> simp [extendWeight, h]
  rw [height, he, he, height, height, add_sub_add_comm]

def logDiag (p : positive d) (i : Fin d) : ℝ := Real.log (p.val i i)

def weight (p : positive d) (i : Fin (d - 1)) : ℝ := prefixSum (logDiag p) (i.val + 1)

theorem weight_mul (p q : positive d) : weight (p * q) = weight p + weight q := by
  funext i
  simp only [weight, prefixSum, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j < d
  · simp only [dite_eq_left h, logDiag, Subgroup.coe_mul, diagonal_mul p.property.1 q.property.1,
      Real.log_mul (p.property.2 _).ne' (q.property.2 _).ne']
  · simp [h]

@[simp] theorem weight_one (d : ℕ) : weight (1 : positive d) = 0 := by
  have h := weight_mul (1 : positive d) 1
  rw [one_mul] at h
  exact (left_eq_add.mp h)

@[simp] theorem weight_inv (p : positive d) : weight p⁻¹ = -weight p := by
  rw [← add_eq_zero_iff_eq_neg, ← weight_mul, inv_mul_cancel, weight_one]

theorem sum_logDiag (p : positive d) : ∑ i, logDiag p i = 0 := by
  have hp := p.property.1
  rw [parabolic_eq] at hp
  have hdet := Matrix.det_of_isUpperTriangular (show p.val.val.IsUpperTriangular from hp)
  have hprod : ∏ i, p.val i i = 1 := hdet.symm.trans p.val.det_coe
  unfold logDiag
  rw [← Real.log_prod (fun i _ => (p.property.2 i).ne'), hprod, Real.log_one]

theorem extendWeight_weight (p : positive d) (n : ℕ) (hn : n ≤ d) :
    extendWeight (weight p) n = prefixSum (logDiag p) n := by
  cases n with
  | zero => simp [prefixSum]
  | succ n =>
    by_cases h : n < d - 1
    · simp only [extendWeight, dite_eq_left h, weight]
    · have he : n + 1 = d := by omega
      rw [he, extendWeight_end, prefix_full, sum_logDiag]

@[simp] theorem height_weight (p : positive d) (i : Fin d) :
    height (weight p) i = logDiag p i := by
  rw [height, extendWeight_weight p _ i.isLt, extendWeight_weight p _ i.isLt.le,
    prefix_succ, add_sub_cancel_left]

theorem continuous_logDiag (i : Fin d) :
    Continuous (fun p : positive d => logDiag p i) := by
  have h : Continuous (fun p : positive d => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (h.matrix_elem i i).log (fun p => (p.property.2 i).ne')

theorem continuous_weight (d : ℕ) : Continuous (weight (d := d)) := by
  apply continuous_pi
  intro i
  unfold weight prefixSum
  apply continuous_finsetSum
  intro j _
  by_cases h : j < d
  · simp only [dite_eq_left h]
    exact continuous_logDiag _
  · simp only [dite_eq_right h]
    exact continuous_const

/-- The sum of all positive roots. -/
def delta (t : Weight d) : ℝ := 2 * ∑ i, t i

theorem delta_add (s t : Weight d) : delta (s + t) = delta s + delta t := by
  simp [delta, Finset.sum_add_distrib, mul_add]

@[simp] theorem delta_neg (t : Weight d) : delta (-t) = -delta t := by
  simp [delta, Finset.sum_neg_distrib]

theorem continuous_delta (d : ℕ) : Continuous (delta (d := d)) := by
  unfold delta
  exact continuous_const.mul (continuous_finsetSum (f := fun i (t : Weight d) => t i)
    Finset.univ fun i _ => continuous_apply i)

/-- Fundamental-weight cocycle on rotations. -/
def sigma (g : G d) (k : rotations d) : Weight d := weight (cocycle g k)

theorem sigma_mul (g h : G d) (k : rotations d) :
    sigma (g * h) k = sigma g (act h k) + sigma h k := by
  rw [sigma, cocycle_mul, weight_mul]
  rfl

theorem sigma_inverse (g : G d) (k : rotations d) :
    sigma g⁻¹ (act g k) = -sigma g k := by
  rw [sigma, cocycle_inverse, weight_inv]
  rfl

theorem continuous_sigma (g : G d) : Continuous (sigma g) :=
  (continuous_weight d).comp (continuous_cocycle g)

end KLP.Haar
