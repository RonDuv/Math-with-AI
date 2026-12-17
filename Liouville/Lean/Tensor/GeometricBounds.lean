import Tensor.Factor
import Tensor.Uniform

/-! Rank estimates from conditional estimates. The quadratic error permits
both a cutoff in the number of events and repeated indices. -/
open scoped BigOperators
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

variable {X Y V T : Type} [AddCommGroup V] [Module F V]

def geometric {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) : Law ℕ :=
  ⟨geom s b, geom_nonneg hs hb, geom_total hs hb⟩

theorem geom_bound {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (a c d : ℝ) :
    (geometric hs hb).Has (fun n : ℕ => c + ((n:ℝ)+1) * (a + d*n) / (s+b))
      (c + (a + 2*d*(b/s))/s) := by
  have hi : (geometric hs hb).Has (fun n => (n:ℝ)+1) (1+b/s) := geom_intervals hs hb
  have hj : (geometric hs hb).Has (fun n => (n:ℝ)*((n:ℝ)+1)) (2*(b/s)*(1+b/s)) :=
    geom_pairs hs hb
  have h := ((geometric hs hb).has_const c).add
    (((hi.mul a).add (hj.mul d)).mul (1/(s+b)))
  have ht : 0 < s+b := by positivity
  rw [show c + 1/(s+b) * (a*(1+b/s) + d*(2*(b/s)*(1+b/s))) =
      c + (a + 2*d*(b/s))/s by field_simp] at h
  apply h.congr
  intro n
  ring

namespace Rates

variable (r : Rates X) (b : Rates Y) {s : ℝ}

theorem condRank_nonneg (hs : 0 < s) (hb : 0 < b.total)
    (g : (X ⊕ Y) → Aut V) (v : V) (n : ℕ) :
    0 ≤ r.condRank b hs hb g v n :=
  (r.hs_condRank b hs hb g v n).nonneg (fun _ => Nat.cast_nonneg _)

theorem condRank_le (hs : 0 < s) (hb : 0 < b.total)
    (g : (X ⊕ Y) → Aut V) (v : V) (n : ℕ) :
    r.condRank b hs hb g v n ≤ ((n:ℝ)+1)/(s+b.total) := by
  have h := (r.hs_condRank b hs hb g v n).le (r.histories_writes b hs hb n)
    (fun _ => Nat.cast_le.mpr (size_le _ _ _))
  simpa [div_eq_mul_inv] using h

theorem pivot_upper (hs : 0 < s) (hb : 0 < b.total)
    (g : (X ⊕ Y) → Aut V) (v : V) {c : ℝ} (hc : 0 ≤ c)
    {L : ℕ} (hL : 0 < L) (hr : ∀ n ≤ L, r.condRank b hs hb g v n ≤ c) :
    (r.union b).pivot g v s ≤ s*c + 2*(1/L)*(b.total/s) := by
  have hd := b.total_pos hs
  have h : (geometric hs hb.le).Has (r.condRank b hs hb g v) ((r.union b).rank g v s) :=
    r.split_rank b hs hb g v
  have hu := geom_bound hs hb.le 0 c (1/L)
  have ht : (r.union b).rank g v s ≤ c + (0+2*(1/L)*(b.total/s))/s := by
    refine h.le hu ?_
    intro n
    by_cases hn : n ≤ L
    · exact (hr n hn).trans (le_add_of_nonneg_right (by positivity))
    · refine (r.condRank_le b hs hb g v n).trans (le_add_of_nonneg_left ?_ |>.trans' ?_)
      · exact hc
      · apply div_le_div_of_nonneg_right _ hd.le
        apply le_mul_of_one_le_right (by positivity)
        have hl : (L:ℝ) ≤ n := by exact_mod_cast le_of_not_ge hn
        rw [zero_add, one_div, ← div_eq_inv_mul]
        exact (one_le_div (by positivity)).mpr hl
  rw [← (r.union b).renewal g v hs]
  have hmul := mul_le_mul_of_nonneg_left ht hs.le
  rwa [mul_add, mul_div_cancel₀ _ hs.ne', zero_add] at hmul

theorem pivot_lower (hs : 0 < s) (hb : 0 < b.total)
    (g : (X ⊕ Y) → Aut V) (v : V) {a d : ℝ}
    (hr : ∀ n : ℕ, ((n:ℝ)+1)*(a-d*n)/(s+b.total) ≤ r.condRank b hs hb g v n) :
    a - 2*d*(b.total/s) ≤ (r.union b).pivot g v s := by
  have h : (geometric hs hb.le).Has (r.condRank b hs hb g v) ((r.union b).rank g v s) :=
    r.split_rank b hs hb g v
  have hl := geom_bound hs hb.le a 0 (-d)
  simp only [zero_add, mul_neg, neg_mul, ← sub_eq_add_neg] at hl
  rw [← (r.union b).renewal g v hs, mul_comm s, ← div_le_iff₀ hs]
  exact hl.le h hr

/-- Averaging over any finite parameter gives the same geometric mixture. -/
theorem split_table [Finite T] (hs : 0 < s) (hb : 0 < b.total)
    (p : Law T) (g : T → (X ⊕ Y) → Aut V) (v : V) :
    (geometric hs hb.le).Has
      (fun n => p.E (fun t => r.condRank b hs hb (g t) v n))
      (p.E (fun t => (r.union b).rank (g t) v s)) := by
  let m := geometric hs hb.le
  let f := fun z : T × ℕ => r.condRank b hs hb (g z.1) v z.2
  have h : (p.both m).Has f (p.E (fun t => (r.union b).rank (g t) v s)) :=
    Law.has_both (fun z => r.condRank_nonneg b hs hb _ _ _)
      (fun t => r.split_rank b hs hb (g t) v) (p.has_finite _)
  apply HasSum.prod_fiberwise h.swap
  intro n
  apply (HasSum.mul_left (m.wt n) (p.has_finite (fun t => f (t,n)))).congr_fun
  intro t
  exact mul_assoc _ _ _

theorem pivot_lower_table [Finite T] [Nonempty T] (hs : 0 < s) (hb : 0 < b.total)
    (p : Law T) (g : T → (X ⊕ Y) → Aut V) (v : V) {a : ℝ} (ha : a ≤ 1)
    {L : ℕ} (hL : 0 < L)
    (hr : ∀ n ≤ L, ((n:ℝ)+1)*a/(s+b.total) ≤
      p.E (fun t => r.condRank b hs hb (g t) v n)) :
    ∃ t, a - 2*(1/L)*(b.total/s) ≤ (r.union b).pivot (g t) v s := by
  let _ := Fintype.ofFinite T
  obtain ⟨t,ht⟩ := p.exists_ge_E (fun t => (r.union b).rank (g t) v s)
  refine ⟨t, ?_⟩
  rw [← (r.union b).renewal (g t) v hs, mul_comm s, ← div_le_iff₀ hs]
  have h := r.split_table b hs hb p g v
  have hl := geom_bound hs hb.le a 0 (-(1/L))
  simp only [zero_add, mul_neg, neg_mul, ← sub_eq_add_neg] at hl
  refine le_trans (hl.le h ?_) ht
  intro n
  have hd := b.total_pos hs
  by_cases hn : n ≤ L
  · refine le_trans ?_ (hr n hn)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (by positivity)) hd.le
  · have he : 1 ≤ 1/(L:ℝ)*n := by
      rw [one_div, ← div_eq_inv_mul]
      exact (one_le_div (by positivity)).mpr (by exact_mod_cast le_of_not_ge hn)
    have hn₀ : 0 ≤ p.E (fun t => r.condRank b hs hb (g t) v n) :=
      (p.has_finite _).nonneg (fun _ => r.condRank_nonneg b hs hb _ _ _)
    exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr (ha.trans he))) hd.le).trans hn₀

end Rates
end LiouvilleProblem.Tensor
