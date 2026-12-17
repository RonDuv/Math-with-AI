import KLP.Prefix.Frequency
import Mathlib.Data.Int.Interval

/-! The common multiplicity bounds for normalized log-frequency cells. -/
open KLP.Haar KLP.Exterior KLP.Shell
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace KLP.Prefix

def cells (x : Weight 7) (r : ℝ) : Finset Cell :=
  Fintype.piFinset (fun i => Finset.Icc ⌈x i - r⌉ ⌊x i + r⌋)

theorem mem_cells {x : Weight 7} {r : ℝ} (hr : 0 ≤ r) (B : Cell) :
    B ∈ cells x r ↔ ‖x - label B‖ ≤ r := by
  rw [cells, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg hr]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, Pi.sub_apply, label, Real.norm_eq_abs, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem card_interval (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((Finset.Icc ⌈x - r⌉ ⌊x + r⌋).card : ℝ) ≤ 2 * r + 1 := by
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊x+r⌋+1-⌈x-r⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    push_cast
    linarith [Int.floor_le (x+r), Int.le_ceil (x-r)]
  · rw [Int.toNat_eq_zero.mpr (le_of_not_ge h)]
    positivity

theorem card_cells (x : Weight 7) {r : ℝ} (hr : 0 ≤ r) :
    ((cells x r).card : ℝ) ≤ (2 * r + 1)^6 := by
  rw [cells, Fintype.card_piFinset, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => card_interval (x i) hr)).trans_eq ?_
  simp [Dir]

theorem overlap {T : Finset Cell} {x : Weight 7} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ B ∈ T, ‖x - label B‖ ≤ r) : (T.card : ℝ) ≤ (2*r+1)^6 := by
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (card_cells x hr)
  exact fun B hB => (mem_cells hr B).mpr (h B hB)

theorem packing {Γ : Subgroup (G 7)} {C R r : ℝ} (h : Packing Γ C)
    (hR : 0 < R) (hr : 1 ≤ 28*R*r) (B : Cell) {S : Finset (G 7)}
    (hS : ∀ g ∈ S, g ∈ Γ) (k : K)
    (hs : ∀ g ∈ S, ‖rate R (tOut g k) - label B‖ ≤ r) :
    ∑ g ∈ S, Real.exp (-(7/8) * dOut g k) ≤ C * (28*R*r)^6 := by
  rcases S.eq_empty_or_nonempty with h0|⟨g,hg⟩
  · rw [h0, Finset.sum_empty]
    exact mul_nonneg (zero_le_one.trans h.one_le) (by positivity)
  refine h.output S hS k (tOut g k) hr (fun x hx => ?_)
  refine (rate_lower hR _ _).trans (le_trans ?_ (le_add_of_nonneg_right (dOut_nonneg _ _)))
  have hd := norm_sub_le_norm_sub_add_norm_sub (rate R (tOut x k)) (label B) (rate R (tOut g k))
  rw [norm_sub_rev (label B)] at hd
  exact (mul_le_mul_of_nonneg_left (hd.trans (add_le_add (hs x hx) (hs g hg)))
    (by positivity)).trans_eq (by ring)

end KLP.Prefix
