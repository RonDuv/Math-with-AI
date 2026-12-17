import SlowGrowth.SamplingTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Conversion of the box estimate into a simultaneous strict contraction.
The threshold is rounded up; the constants below include this rounding. -/

set_option autoImplicit false
open scoped Classical
open Finset

namespace SlowGrowth.Sampling

/-- A common matrix of masks works for every compatible family of block costs. -/
def Selected (A X : Type) (k L _E : ℕ) (θ : ℝ) (C : ℕ)
    (τ : X → List A → ℕ) : Prop :=
  ∃ f : Fin (2^(2*k)) → Fin L → X,
   ∀ B : Fin (2^(2*k)) → List A → ℕ,
    (∀ j l w, B j w ≤ τ (f j l) w) →
    (∀ j u v, B j (u ++ v) ≤ B j u + B j v + 2 * 2^k * L) →
    (∀ j w, B j w ≤ w.length) →
    ∀ w : List A, ((∑ j, B j w : ℕ) : ℝ)
        ≤ (2:ℝ)^(2*k) * (θ * w.length + C)

/-- A finite first-moment inequality, in the exact form used by the selection. -/
theorem half_of_sum {X : Type} [Fintype X] (t : X → ℕ) (E : ℕ)
    (h : 2 * ((∑ x, t x : ℕ) : ℝ) ≤ (Fintype.card X : ℝ) * E) :
    Fintype.card X ≤ 2 * (Finset.univ.filter (fun x => t x ≤ E)).card := by
  have hn : 2 * (∑ x, t x) ≤ Fintype.card X * E := by exact_mod_cast h
  let S := univ.filter (fun x => ¬ t x ≤ E)
  have hs : S.card * (E+1) ≤ ∑ x, t x := by
    calc
      _ = ∑ _x ∈ S, (E+1) := by simp
      _ ≤ ∑ x ∈ S, t x := by
        apply Finset.sum_le_sum
        intro x hx
        exact Nat.lt_of_not_ge (mem_filter.mp hx).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (subset_univ _)
  have hc := Finset.card_filter_add_card_filter_not (s := univ) (fun x => t x ≤ E)
  rw [Finset.card_univ] at hc
  change _ + S.card = _ at hc
  by_contra hbad
  have hbig : Fintype.card X < 2 * S.card := by omega
  have hle := Nat.mul_le_mul_right E hbig.le
  nlinarith

private def charge (k E : ℕ) : ℕ :=
  (2*E + 2*2^k*(4*k+12) + 2)*(2*k+1) + 2*2^k*(4*k+12)

private theorem enough_trials (k a : ℕ) (ha : a ≤ 1024) :
    (2 * 2^(2*k)) * (a * 2^(2*k)) ≤ 2^(4*k+12) := by
  calc
    _ ≤ (2 * 2^(2*k)) * (1024 * 2^(2*k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
    _ = 2^11 * (2^(2*k) * 2^(2*k)) := by ring
    _ = 2^(11+(2*k+2*k)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem radius_power (k : ℕ) :
    (2 : ℝ)^k ≤ (2:ℝ)^(2*k) * ((128:ℝ)/255)^k := by
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem slope_upper (k E : ℕ) (hk : 12 ≤ k)
    (hE : (E:ℝ) ≤ 2 * (2:ℝ)^(2*k) * ((128:ℝ)/255)^k + 1) :
    4 * ((charge k E : ℝ) / (2:ℝ)^(2*k)) ≤
      512 * (k:ℝ)^2 * ((128:ℝ)/255)^k := by
  let U := (2:ℝ)^(2*k) * ((128:ℝ)/255)^k
  have hR : (2:ℝ)^k ≤ U := radius_power k
  have hU : 1 ≤ U := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hR
  have hu : 0 ≤ U := by linarith
  have hkr : (12:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : U ≤ (k:ℝ)*U := by nlinarith
  have h2 : (k:ℝ)*U ≤ (k:ℝ)^2 * U := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) hu
  have he : (E:ℝ) ≤ 3*U := by
    have he' : (E:ℝ) ≤ 2*U + 1 := by simpa only [U, mul_assoc] using hE
    linarith
  have hD : 2*(2:ℝ)^k*(4*(k:ℝ)+12) ≤ 10*k*U := by
    calc
      _ ≤ 2*U*(5*(k:ℝ)) := by gcongr; linarith
      _ = _ := by ring
  have hbase : 2*(E:ℝ) + 2*(2:ℝ)^k*(4*(k:ℝ)+12) + 2 ≤ 18*k*U := by linarith
  have hfull : (charge k E : ℝ) ≤ 64 * k^2 * U := by
    unfold charge
    push_cast
    calc
      _ ≤ (18*(k:ℝ)*U)*(3*k) + 10*k*U := by gcongr; linarith
      _ ≤ 64*(k:ℝ)^2*U := by linarith
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ 512 * (k:ℝ)^2 * U := by nlinarith
    _ = _ := by unfold U; ring

private theorem degree_upper (k : ℕ) (hk : 12 ≤ k) :
    ((2 * 2^k * (4*k+12) * 2^(2*k) + 3 : ℕ) : ℝ) ≤
      16 * (k:ℝ) * 8^k := by
  have hkr : (12:ℝ) ≤ k := by exact_mod_cast hk
  have h8 : (1:ℝ) ≤ 8^k := one_le_pow₀ (by norm_num)
  push_cast
  have he : (2:ℝ)^k * 2^(2*k) = 8^k := by
    rw [pow_mul, ← mul_pow]
    norm_num
  calc
    _ = 2 * (4*(k:ℝ)+12) * 8^k + 3 := by rw [← he]; ring
    _ ≤ _ := by nlinarith

private theorem numerical_slack (k : ℕ) (hk : k = 2048) :
    (512 * (k:ℝ)^2 * ((128:ℝ)/255)^k)^16 * (16 * (k:ℝ) * 8^k)^5 < 1 := by
  have hbase : ((128:ℝ)/255)^16 * 8^5 ≤ 2/3 := by norm_num
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 1024 := ⟨1024, rfl⟩
  have hscale : (512 * (k:ℝ)^2)^16 * (16 * (k:ℝ))^5 < 2^m := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = 11 := ⟨11, rfl⟩
    rw [show (k:ℝ) = 2^j by rw [hk, hj]; norm_num,
      show (512:ℝ) = 2^9 by norm_num, show (16:ℝ) = 2^4 by norm_num,
      ← pow_mul (2:ℝ) j 2, ← pow_add (2:ℝ) 9 (j*2), ← pow_add (2:ℝ) 4 j,
      ← pow_mul (2:ℝ) (9+j*2) 16, ← pow_mul (2:ℝ) (4+j) 5, ← pow_add]
    have hpow := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
      (by omega : (9+j*2)*16 + (4+j)*5 < m)
    exact hpow
  have hsmall : ((2:ℝ)/3)^k ≤ (1/2)^m := by
    rw [show k = 2*m by omega, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ = ((512 * (k:ℝ)^2)^16 * (16 * (k:ℝ))^5) *
        (((128:ℝ)/255)^16 * 8^5)^k := by
      rw [mul_pow (512 * (k:ℝ)^2), mul_pow (16*(k:ℝ)), mul_pow (((128:ℝ)/255)^16)]
      rw [← pow_mul ((128:ℝ)/255) k 16, Nat.mul_comm k 16, pow_mul,
        ← pow_mul (8:ℝ) k 5, Nat.mul_comm k 5, pow_mul]
      ring
    _ ≤ ((512 * (k:ℝ)^2)^16 * (16 * (k:ℝ))^5) * (1/2)^m := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (by positivity) hbase k).trans hsmall
    _ < 2^m * ((1:ℝ)/2)^m :=
      mul_lt_mul_of_pos_right hscale (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The parameters are chosen before either the box distribution or the
alphabet is supplied. The slope has room for a factor four at the interface. -/
theorem parameters :
    ∃ (k L E : ℕ) (θ : ℝ) (C : ℕ),
      0 < k ∧ 0 < L ∧ 0 < E ∧ 0 < θ ∧
      2 * (2:ℝ)^(2*k) * ((128:ℝ)/255)^k ≤ E ∧
      (4 * θ)^16 * (((2 * 2^k * L * 2^(2*k) + 3 : ℕ) : ℝ))^5 < 1 ∧
      ∀ (A X : Type) [Fintype A] [Fintype X] [Nonempty X],
        Fintype.card A ≤ 1024 →
        ∀ τ : X → List A → ℕ,
         (∀ w : List A, w.length ≤ 2^(2*k) →
           Fintype.card X ≤ 2 * (Finset.univ.filter (fun x => τ x w ≤ E)).card) →
         Selected A X k L E θ C τ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2048 := ⟨2048, rfl⟩
  have hk' : 12 ≤ k := by omega
  let U := 2 * (2:ℝ)^(2*k) * ((128:ℝ)/255)^k
  let E := ⌈U⌉₊
  let θ := (charge k E : ℝ) / (2:ℝ)^(2*k)
  have hU : 0 < U := by unfold U; positivity
  have hE : U ≤ (E:ℝ) := Nat.le_ceil U
  have he : 0 < E := Nat.lt_ceil.mpr (by simpa using hU)
  have hθ : 0 < θ := by unfold θ charge; positivity
  refine ⟨k, 4*k+12, E, θ, charge k E, by omega, by omega, he, hθ, hE, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ (numerical_slack k hk)
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (slope_upper k E hk' (Nat.ceil_lt_add_one hU.le).le) 16)
      (pow_le_pow_left₀ (by positivity) (degree_upper k hk') 5)
      (by positivity) (by positivity)
  intro A X _ _ _ ha τ hτ
  obtain ⟨f, hf⟩ := choose_with_bound τ E (2*k) (4*k+12) (2*2^k*(4*k+12))
      (enough_trials k _ ha) hτ
  refine ⟨f, ?_⟩
  intro B hdom hB hlen w
  have hb : ∑ j, B j w ≤ (w.length + 2^(2*k)) * charge k E :=
    hf B hdom hB hlen w
  have hb' : ((∑ j, B j w : ℕ) : ℝ) ≤
      ((w.length : ℝ) + (2:ℝ)^(2*k)) * (charge k E : ℝ) := by exact_mod_cast hb
  refine hb'.trans (le_of_eq ?_)
  unfold θ
  have hp : (2:ℝ)^(2*k) ≠ 0 := by positivity
  field_simp

end SlowGrowth.Sampling
