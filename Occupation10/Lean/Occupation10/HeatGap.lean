import Occupation10.HeatMark
import Occupation10.HeatTransfer

/-! A uniform lower bound on the marked energy gives a linear bound on occupation. -/
set_option autoImplicit false
open scoped Classical ENNReal InnerProductSpace Pointwise
noncomputable section

namespace Occupation10.Heat
variable {G : Type} [Group G] {μ : G → ℝ≥0∞} {ℓ : G → ℕ} {S F : Finset G}

def Test (S : Finset G) (t : ℝ) (f : G →₀ ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ f ≠ 0 ∧ energy S f ≤ t * ‖f‖^2

def Approx (S : Finset G) : Prop := ∀ t : ℝ, 0 < t → ∃ f, Test S t f

theorem no_approx (hn : ¬ Approx S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : G →₀ ℝ, (∀ x, 0 ≤ f x) → δ * ‖f‖^2 ≤ energy S f := by
  by_contra he
  apply hn
  intro δ hδ
  by_contra h
  refine he ⟨δ, hδ, ?_⟩
  intro f hf
  by_cases h0 : f = 0
  · rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact energy_nonneg _ _
  exact le_of_not_gt (fun hlt => h ⟨f, hf, h0, hlt.le⟩)

theorem gap_contraction (hl : Law μ) (hm : Marks S) (hn : ¬ Approx S) :
    ∃ T : Finset G, ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ F : Finset G, T ⊆ F → ∀ v : G →₀ ℝ, (∀ x, 0 ≤ v x) → ‖P μ F v‖ ≤ a * ‖v‖ := by
  obtain ⟨δ, hδ, he⟩ := no_approx hn
  obtain ⟨T, c, hc, hc'⟩ := compare_mark hl hm
  let σ := min (c * δ) 1
  have hs : 0 < σ := lt_min (by positivity) zero_lt_one
  have hs1 : σ ≤ 1 := min_le_right _ _
  let a : ℝ := 1 - σ / 2
  have ha : 0 < a := by dsimp [a]; linarith
  refine ⟨T, a, ha, by dsimp [a]; linarith, ?_⟩
  intro F hF v hv
  have hd : σ * ‖v‖^2 ≤ ‖v‖^2 - ‖P μ F v‖^2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (he v hv) hc.le).trans (hc' F hF v)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine le_trans (b := (1 - σ) * ‖v‖^2) (by linarith) ?_
  exact mul_le_mul_of_nonneg_right (by dsimp [a]; nlinarith [sq_nonneg σ]) (sq_nonneg _)

def ones (A : Finset G) : G →₀ ℝ :=
  Finsupp.onFinset A (fun x => if x ∈ A then 1 else 0)
    (by intro x h; by_contra hx; exact h (by simp [hx]))

omit [Group G] in
@[simp] theorem ones_apply (A : Finset G) (x : G) : ones A x = if x ∈ A then 1 else 0 := rfl

omit [Group G] in
theorem ones_pos (A : Finset G) (x : G) : 0 ≤ ones A x := by
  simp only [ones_apply]
  split <;> norm_num

omit [Group G] in
@[simp] theorem ones_support (A : Finset G) : (ones A).support = A := by
  ext x
  simp [Finsupp.mem_support_iff]

omit [Group G] in
theorem ones_sq (A : Finset G) : ‖ones A‖^2 = (A.card : ℝ) := by
  rw [norm_sq_count, ones_support]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (by
    intro i hi; simp [hi])]
  simp

omit [Group G] in
theorem ones_inner (A : Finset G) {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) :
    ⟪f, ones A⟫_ℝ ≤ total f := by
  rw [inner_count, total]
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_of_le_one_right (hf x) (by rw [ones_apply]; split <;> norm_num)

theorem ones_unit : ‖ones ({1} : Finset G)‖ = 1 := by
  have h : ‖ones ({1} : Finset G)‖^2 = 1 := by simp [ones_sq]
  nlinarith [norm_nonneg (ones ({1} : Finset G))]

theorem ones_pow_bound (hm : Marks S) (r : ℕ) : ‖ones (S ^ r)‖ ≤ (S.card : ℝ)^r := by
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast hm.1.card_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [ones_sq]
  have hcard : (↑(S ^ r).card : ℝ) ≤ (S.card : ℝ)^r := by exact_mod_cast Finset.card_pow_le
  exact hcard.trans (le_self_pow₀ (one_le_pow₀ hc) (by decide))

/-- A trivial bound before a deterministic cutoff and summable translated tail afterward. -/
theorem sum_cutoff {u : ℕ → ℝ} {a : ℝ} {N : ℕ}
    (ha : 0 < a) (ha1 : a < 1)
    (hu : ∀ n, 0 ≤ u n) (hu1 : ∀ n, u n ≤ 1) (ht : ∀ n, u (n+N) ≤ a^n) :
    Summable u ∧ (∑' n, u n) ≤ N + (1-a)⁻¹ := by
  have hg := summable_geometric_of_lt_one ha.le ha1
  have htail : Summable (fun n => u (n+N)) :=
    Summable.of_nonneg_of_le (fun n => hu _) ht hg
  have hs : Summable u := (summable_nat_add_iff N).mp htail
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add N, ← tsum_geometric_of_lt_one ha.le ha1]
  refine add_le_add ?_ (htail.tsum_le_tsum ht hg)
  simpa using Finset.sum_le_sum (s := Finset.range N) (fun n _ => hu1 n)

theorem gap_case (hl : Law μ) (hm : Marks S) (h1 : 1 ∈ S) (hrep : Represents S ℓ)
    (hn : ¬ Approx S) : Quadratic ℓ μ := by
  obtain ⟨T, a, ha, ha1, hcon⟩ := gap_contraction hl hm hn
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast hm.1.card_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc) ha1
  have hb := (lt_div_iff₀ hc).mp hk
  let C := (k : ℝ) + (1-a)⁻¹
  have hca : 0 < 1-a := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro r hr
  rw [← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_pow (Nat.cast_nonneg r), ← ENNReal.ofReal_mul hC]
  apply lift_cut μ ℓ r T
  intro F hT hF
  let f := ones ({1} : Finset G)
  let g := ones (S ^ r)
  let u (n : ℕ) := ⟪(P μ F)^[n] f,g⟫_ℝ
  have hu (n : ℕ) : 0 ≤ u n := inner_pos (Pn_pos (ones_pos _) _) (ones_pos _)
  have hu1 (n : ℕ) : u n ≤ 1 := by
    refine (ones_inner _ (Pn_pos (ones_pos _) _)).trans ((Pn_total hl F (ones_pos _) _).trans ?_)
    simp [total]
  have hdecay (n : ℕ) : ‖(P μ F)^[n] f‖ ≤ a^n := by
    induction n with
    | zero => rw [pow_zero, Function.iterate_zero_apply]; exact ones_unit.le
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hcon F hT _ (Pn_pos (ones_pos _) _)).trans (mul_le_mul_of_nonneg_left ih ha.le)
  have htail (n : ℕ) : u (n+k*r) ≤ a^n := by
    calc
      _ ≤ ‖(P μ F)^[n+k*r] f‖ * ‖g‖ := real_inner_le_norm _ _
      _ ≤ a^(n+k*r) * (S.card : ℝ)^r := mul_le_mul (hdecay _) (ones_pow_bound hm r)
        (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [pow_add, pow_mul, mul_assoc, ← mul_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hb.le)
  obtain ⟨hs, ht⟩ := sum_cutoff ha ha1 hu hu1 htail
  refine by_overlap hl hF (B := 1) zero_lt_one (f := f) (g := g)
    (ones_pos _) (ones_pos _) ?_ hs ?_
  · intro x hx
    simp [f, g, inner_count, padded h1 hrep hx]
  · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hr2 : (r : ℝ) ≤ (r : ℝ)^2 := le_self_pow₀ hr1 (by decide)
    have hu' : ((k*r : ℕ) : ℝ) + (1-a)⁻¹ ≤ C * (r : ℝ)^2 := by
      rw [Nat.cast_mul]
      dsimp [C]
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg _))
        (le_mul_of_one_le_right (by positivity) (hr1.trans hr2))
    exact (ht.trans hu').trans (by rw [one_mul]; linarith [show 0 ≤ C * (r : ℝ)^2 by positivity])

end Occupation10.Heat
