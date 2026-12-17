import Tensor.Infinite

/-! Extend the truncated estimates to the whole record sequence and take
the infimum over positive stopping rates. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

theorem small_delta {ε : ℝ} (he : 0 < ε) : ∃ i, 6*delta (i+1) < ε := by
  obtain ⟨i,hi⟩ := exists_nat_gt (6/ε)
  have hn : (i:ℝ) < (2:ℝ)^(i+1+10) := by
    exact_mod_cast lt_trans (by omega : i < i + 1 + 10) (i+1+10).lt_two_pow_self
  refine ⟨i, ?_⟩
  unfold delta
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ he).mp (hi.trans hn)

namespace Plan
variable {X : Type} (p : Plan) {read : X → List (Letter p.C)} {r : Rates X} (T : p.Tables)

theorem fast_exists {s : ℝ} (hs : 0 < s) : ∃ i, p.fast i ≤ s := by
  obtain ⟨i,hi⟩ := exists_nat_gt (1/s)
  refine ⟨i,?_⟩
  have ht := (div_lt_iff₀ hs).mp hi
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (i:ℝ)+1)
  linarith [p.fast_small i]

theorem compare_global {q : ∀ i, (p.C i).A → ℝ}
    (tr : Trace p.C p.d.γ p.d.η q read r) (i : ℕ) :
    |r.pivot (word read (p.label T)) p.star (p.fast i) -
      restricted r read (2*(i+1)) (p.initial T (i+1)) (p.point (i+1)) (p.fast i)| ≤
      2 * delta (i+1) := by
  let c := 2*(i+1)
  have hn : 0 ≤ 2*p.d.γ c := mul_nonneg (by norm_num) (p.d.γ_pos _).le
  have h := r.below_limit read tr (fun j => (p.d.γ_pos j).le) p.d.γ_sum c (p.d.γ_tail c)
  rw [p.restrict_global]
  have he := (includeBelow r read c).perturb (fun x => word read (p.label T) x.val)
    (word read (p.label T)) p.star p.star_ne (fun _ => rfl) (p.fast_pos i) hn h
  exact he.trans (p.future i)

theorem P_at_fast (tr : p.TrP read r) (i : ℕ) :
    r.pivot (word read (p.label T)) p.star (p.fast i) ≤ 6*delta (i+1) := by
  have h₁ := p.upper_all tr i T
  have h₂ := (abs_le.mp (p.compare_global T tr i)).2
  linarith only [h₁,h₂]

theorem Q_at_fast (tr : p.TrQ read r) (i : ℕ) (hT : p.safe read r (i+1) T) :
    1/3 ≤ r.pivot (word read (p.label T)) p.star (p.fast i) := by
  have h₁ := hT.trans (restricted_mono r read _ (p.initial T (i+1)) (p.point (i+1))
    (p.point_ne (i+1)) (p.slow_pos _) (p.fast_ge i))
  have h₂ := (abs_le.mp (p.compare_global T tr i)).1
  linarith only [h₁,h₂,delta_pos (i+1)]

theorem inf_P (tr : p.TrP read r) :
    (⨅ s : {s : ℝ // 0 < s}, r.pivot (word read (p.label T)) p.star s) = 0 := by
  let _ : Nonempty {s : ℝ // 0 < s} := ⟨⟨1,zero_lt_one⟩⟩
  let f := fun s : {s : ℝ // 0 < s} => r.pivot (word read (p.label T)) p.star s
  have hn (s : {s : ℝ // 0 < s}) : 0 ≤ f s := r.pivot_nonneg _ _ s.property
  have hb : BddBelow (Set.range f) := ⟨0,by rintro _ ⟨s,rfl⟩; exact hn s⟩
  refine le_antisymm ?_ (le_ciInf hn)
  by_contra! h
  obtain ⟨i,hi⟩ := small_delta h
  exact hi.not_ge ((ciInf_le hb ⟨p.fast i,p.fast_pos i⟩).trans (p.P_at_fast T tr i))

theorem inf_Q (tr : p.TrQ read r) (hT : ∀ j, p.safe read r j T) :
    0 < ⨅ s : {s : ℝ // 0 < s}, r.pivot (word read (p.label T)) p.star s := by
  let _ : Nonempty {s : ℝ // 0 < s} := ⟨⟨1,zero_lt_one⟩⟩
  refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (le_ciInf ?_)
  intro s
  obtain ⟨i,hi⟩ := p.fast_exists s.property
  exact (p.Q_at_fast T tr i (hT _)).trans
    (r.pivot_mono _ _ p.star_ne (p.fast_pos i) hi)

end Plan
end LiouvilleProblem.Tensor
