import Boundary.Recover
import Boundary.Compression

/-!
# Sublinear entropy of the projected law

The finite code needs at most 40 k^3 coordinates, with at most k^80
possibilities in each. The word length is k^4. A separate estimate bounds
the cost of recording the whole word when a line displacement is large.
-/

open Finset Real
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical RankTest Tensor Ray Bank

variable {J U : Type} [AddCommGroup U] [Module F U]

theorem record_count {k : ℕ} (hk : 2 ≤ k) (S : Finset (Tensor.Aut U)) (hs : S.card ≤ k^64) :
    (((values k S).card ^ (keys k).card : ℕ) : ℝ) ≤ exp (3200 * k^3 * log k) := by
  have hp : 0 < k := by omega
  have he : (values k S).card ^ (keys k).card ≤ k^(3200 * k^3) := by
    refine (Nat.pow_le_pow_left (values_card hk S hs) _).trans ?_
    have hc := keys_card hk
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  refine (Nat.cast_le.mpr he).trans_eq ?_
  rw [Nat.cast_pow]
  have hx : 0 < (k : ℝ) ^ (3200 * k^3) := by positivity
  rw [← exp_log hx,log_pow]
  push_cast
  rfl

theorem word_count (k : ℕ) :
    ((Fintype.card (Option Color) ^ (k^4) : ℕ) : ℝ) = exp ((k : ℝ)^4 * log 7) := by
  have hc : Fintype.card (Option Color) = 7 := by norm_num [Color,Fintype.card_prod]
  rw [hc,Nat.cast_pow,← exp_log (by positivity : 0 < ((7 : ℕ) : ℝ) ^ (k^4)),log_pow]
  push_cast
  rfl

theorem bad_cost (W : Charge) {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ)^4 * log 7 * W.law.prob (k^4) (fun l => ¬ safe (k^3) l) ≤ 36 * k^2 := by
  have hp : 0 < k := by omega
  have h := prob_not_safe W (k^3) (k^4)
  push_cast at h
  have ht : (k : ℝ)^4 * W.law.prob (k^4) (fun l => ¬ safe (k^3) l) ≤ 6 * k^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ)^2)
    linarith only [h]
  have hl : log 7 ≤ 6 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7)]
  have hl' : 0 ≤ log 7 := log_nonneg (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left ht hl',
    mul_le_mul_of_nonneg_right hl (sq_nonneg (k : ℝ))]

variable (G : Ray.Geometry J) (h : J → Bool → Tensor.Aut U)
variable (hr : ∀ j b, h j (!b) = (h j b)⁻¹) (W : Charge)

theorem sparse_estimate {k : ℕ} (hs : SparseAt G k) {S : Finset (Tensor.Aut U)}
    (L : LabelsAt G h k S) (hc : S.card ≤ k^64) :
    entropy W.law (motion (colorAction G h hr)) (k^4) ≤
      3200 * k^3 * log k + 36 * k^2 + 2 := by
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := hs.large; omega)
  have hlog := log_nonneg hk
  refine (entropy_code W.law (motion (colorAction G h hr)) (k^4) (fun l => ¬safe (k^3) l)
    (keys k) (values k S) (code G h k) ?_ ?_ (by positivity)
    (record_count hs.large S hc) (word_count k).le).trans ?_
  · exact fun l hl he => code_mem G h hs L l hl (not_not.mp he)
  · exact fun l m hl hm ht hu he =>
      code_determines hr hs hl hm (not_not.mp ht) (not_not.mp hu) he
  · exact add_le_add_left (add_le_add_right (bad_cost W hs.large) _) _

private theorem sparse_arithmetic {k m : ℝ} (hm : 1 ≤ m) (hk : m^2 ≤ k) :
    m * (3200 * k^3 * log k + 36 * k^2 + 2) ≤ 6438 * k^4 := by
  have hm' : 0 < m := by linarith
  have hmk : m ≤ k := by nlinarith
  have hk' : 0 < k := hm'.trans_le hmk
  have hlog : m * log k ≤ 2*k := by
    have h₁ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hm') hm'.le
    have h₂ := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (div_pos hk' hm')) hm'.le
    rw [log_div hk'.ne' hm'.ne',sub_mul,sub_mul, div_mul_cancel₀ _ hm'.ne'] at h₂
    linarith
  have hk₁ : 1 ≤ k := hm.trans hmk
  have hk₃ : k^3 ≤ k^4 := pow_le_pow_right₀ hk₁ (by decide)
  have hk₄ : k ≤ k^4 := by simpa using pow_le_pow_right₀ hk₁ (by decide : 1 ≤ 4)
  linarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ k^3 by positivity),
    mul_le_mul_of_nonneg_right hmk (sq_nonneg k), hk₃, hmk, hk₄]

def SparseLabels : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ SparseAt G k ∧
    ∃ S : Finset (Tensor.Aut U), LabelsAt G h k S ∧ S.card ≤ k^64

theorem projected_sublinear (hs : SparseLabels G h) :
    Sublinear W.law (motion (colorAction G h hr)) := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1 : ℝ) (6438/ε))
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm
  rw [div_lt_iff₀ hε] at hm₂
  obtain ⟨k,hk,hs,S,L,hc⟩ := hs (m^2)
  have hk' : 0 < k := by have := hs.large; omega
  refine ⟨k^4,(sparse_estimate G h hr W hs L hc).trans_lt ?_⟩
  push_cast
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
  have hmk : (m:ℝ)^2 ≤ k := by exact_mod_cast hk
  refine (sparse_arithmetic hm₁.le hmk).trans_lt ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hm₂ (by positivity)

end LiouvilleProblem.Boundary
