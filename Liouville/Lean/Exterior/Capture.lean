import Exterior.Binary
import Exterior.Counts

/-! # Capturing a common window in one independent block -/

set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Exterior

open Matrix Polynomial Module
open LiouvilleProblem.RankTest LiouvilleProblem.Bank

variable {A k ι : Type} [Field k] [Algebra F k] [Fintype ι] [DecidableEq ι]
  {W R B : ℕ} {g : A → Matrix ι ι k[X]}

/-- The rank increase due to one additional letter. -/
def rise (g : A → Matrix ι ι k[X]) (x : List (Activity A k ι W))
    (a : Activity A k ι W) : ℝ := size g (x++[a]) - size g x

theorem rise_nonneg (x : List (Activity A k ι W)) (a : Activity A k ι W) :
    0 ≤ rise g x a := by
  rw [rise, sub_nonneg, size, size]
  exact_mod_cast shots_growth F g x [a]

theorem rise_one (x : List (Activity A k ι W)) (w : window k ι W)
    (h : polyF F (advance g x) w.val ∉ shots F g x) :
    1 ≤ rise g x (.inr w) := by
  have hi : polyF F (advance g x) w.val ∈ shots F g (x++[.inr w]) := by
    rw [shots_append]
    refine Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨w.val,?_,rfl⟩)
    rw [shots, shots, sup_bot_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have ht : shots F g x < shots F g (x++[.inr w]) :=
    lt_of_le_not_ge (shots_mono_append F g x _) (fun hh => h (hh hi))
  have hr := Submodule.finrank_lt_finrank_of_lt ht
  rw [rise, le_sub_iff_add_le, add_comm, size, size]
  exact_mod_cast hr

def waiting (g : A → Matrix ι ι k[X]) (B : ℕ) (x : List (Activity A k ι W)) : Prop :=
  countA x ≤ 2*B ∧ ¬ win F k ι (2*B) ≤ shots F g x

theorem waiting_append {x y : List (Activity A k ι W)} (h : waiting g B (x++y)) :
    waiting g B x := by
  obtain ⟨hc,hw⟩ := h
  rw [count_append] at hc
  exact ⟨by omega, fun h => hw (h.trans (shots_mono_append F g x y))⟩

/-- Counterpart of a sample whose translate lies outside the current span. -/
theorem outside_pair (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    {x : List (Activity A k ι (4*B))} (hw : waiting g B x) :
    ∃ u : window k ι (4*B), ∀ w : window k ι (4*B),
      1 ≤ rise g x (.inr w) + rise g x (.inr (w+u)) := by
  obtain ⟨hc,hw⟩ := hw
  have ho : ∃ u : window k ι (4*B), polyF F (advance g x) u.val ∉ shots F g x := by
    by_contra! h
    apply hw
    apply (win_cover F hs hd x (B := 2*B) (M := 4*B) (by omega)).trans
    rintro _ ⟨v,hv,rfl⟩
    exact h ⟨v,hv⟩
  obtain ⟨u,hu⟩ := ho
  refine ⟨u, fun w => ?_⟩
  by_cases h : polyF F (advance g x) w.val ∈ shots F g x
  · have hn : polyF F (advance g x) (w+u).val ∉ shots F g x := by
      intro hy
      change polyF F (advance g x) (w.val+u.val) ∈ shots F g x at hy
      rw [map_add] at hy
      have hd := (shots F g x).sub_mem hy h
      rw [add_sub_cancel_left] at hd
      exact hu hd
    exact (rise_one x _ hn).trans (le_add_of_nonneg_left (rise_nonneg x _))
  · exact (rise_one x _ h).trans (le_add_of_nonneg_right (rise_nonneg x _))

theorem pair_average {U : Type} [AddCommGroup U] [Fintype U] (hR : 2 ≤ R)
    (f : U → ℝ) (u : U) (hu : ∀ w, 1 ≤ f w + f (w+u)) :
    1/4 ≤ ∑ w, fee R U * f w := by
  have hh : (∑ w, fee R U * f (w+u)) = ∑ w, fee R U * f w :=
    Equiv.sum_comp (Equiv.addRight u) (fun w => fee R U * f w)
  have hl : (∑ _ : U, fee R U) ≤ ∑ w, (fee R U * f w + fee R U * f (w+u)) :=
    Finset.sum_le_sum fun w _ => by
      rw [← mul_add]
      exact le_mul_of_one_le_right (fee_pos U hR).le (hu w)
  rw [fee_sum, Finset.sum_add_distrib, hh] at hl
  linarith [rate_le hR]

variable [Fintype A] [Fintype k] (P : Law A) (hR : 2 ≤ R)

/-- Lower bound for the mean rank gain after a fixed prefix. -/
theorem conditional_gain (hs : ∀ a, g a * g a = 1)
    (hd : ∀ a i j, (g a i j).natDegree ≤ 1) (x : List (Activity A k ι (4*B))) :
    size g x + (1/4) * bit (waiting g B x) ≤
      ∑ a, (mixed P (window k ι (4*B)) hR).val a * size g (x++[a]) := by
  let L := mixed P (window k ι (4*B)) hR
  have he : (∑ a, L.val a * rise g x a) =
      (∑ a, L.val a * size g (x++[a])) - size g x := by
    simp only [rise, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, L.norm, one_mul]
  rw [add_comm, ← le_sub_iff_add_le, ← he]
  by_cases hw : waiting g B x
  · simp only [bit,ite_eq_left hw,mul_one]
    obtain ⟨u,hu⟩ := outside_pair hs hd hw
    rw [Fintype.sum_sum_type]
    apply le_add_of_nonneg_of_le
    · exact Finset.sum_nonneg fun a _ => mul_nonneg (L.nonneg _) (rise_nonneg _ _)
    · exact pair_average hR (fun w => rise g x (.inr w)) u hu
  · simp only [bit,ite_eq_right hw,mul_zero]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (L.nonneg _) (rise_nonneg _ _)

theorem waiting_anti (L : Law (Activity A k ι W)) (n : ℕ) :
    L.prob (n+1) (waiting g B) ≤ L.prob n (waiting g B) := by
  rw [Law.prob, Law.prob, L.split]
  apply L.mono
  intro x _
  exact L.le _ fun _ _ => bit_mono waiting_append

theorem wait_gain (B n : ℕ) (hs : ∀ a, g a * g a = 1)
    (hd : ∀ a i j, (g a i j).natDegree ≤ 1) :
    n * (mixed P (window k ι (4*B)) hR).prob n (waiting g B) ≤
      4 * (mixed P (window k ι (4*B)) hR).E n (size g) := by
  let L := mixed P (window k ι (4*B)) hR
  induction n with
  | zero => simp [Law.zero, size, shots]
  | succ n ih =>
    have he : L.E n (size g) + (1/4) * L.prob n (waiting g B) ≤ L.E (n+1) (size g) := by
      rw [Law.prob, ← L.mul, ← L.add, snoc]
      exact L.mono _ fun x _ => conditional_gain P hR hs hd x
    have h := mul_le_mul_of_nonneg_left (waiting_anti (g := g) (B := B) L n)
      (Nat.cast_nonneg (α := ℝ) (n+1))
    change (n : ℝ) * L.prob n (waiting g B) ≤ 4 * L.E n (size g) at ih
    apply h.trans
    change _ ≤ 4 * L.E (n+1) (size g)
    rw [Nat.cast_succ]
    linarith only [he,ih]

/-- Binary dimension contributed by one monomial in every coordinate. -/
def width (k ι : Type) [Field k] [Algebra F k] [Fintype ι] : ℕ :=
  finrank F k * Fintype.card ι

theorem block_rank (B : ℕ) (hd : ∀ a i j, (g a i j).natDegree ≤ 1) :
    (mixed P (window k ι (4*B)) hR).E (R*B) (size g) ≤
      (width k ι : ℝ) * (5*B) := by
  let L := mixed P (window k ι (4*B)) hR
  have he : L.E (R*B) (size g) ≤ L.E (R*B) (fun x =>
      (width k ι : ℝ) * (((4*B : ℕ) : ℝ) + countA x)) := by
    apply L.mono
    intro x _
    unfold size width
    exact_mod_cast shots_rank_le F hd x
  rw [Law.mul, Law.add, Law.const, count_scaled] at he
  apply he.trans_eq
  push_cast
  ring

theorem capture_prob (hs : ∀ a, g a * g a = 1) (hd : ∀ a i j, (g a i j).natDegree ≤ 1)
    (hu : R = 100 * width k ι) (hB : 4 ≤ B) :
    1/2 ≤ (mixed P (window k ι (4*B)) hR).prob (R*B)
      (fun x => win F k ι (2*B) ≤ shots F g x) := by
  let L := mixed P (window k ι (4*B)) hR
  have hw : L.prob (R*B) (waiting g B) ≤ 1/4 := by
    have hc := (wait_gain P hR B (R*B) hs hd).trans
      (mul_le_mul_of_nonneg_left (block_rank P hR B hd) (by norm_num : (0:ℝ) ≤ 4))
    have hp : 0 < R*B := Nat.mul_pos (by omega) (by omega)
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hp : (0:ℝ) < ((R*B : ℕ) : ℝ))
    apply hc.trans
    rw [hu]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (width k ι))
      (Nat.cast_nonneg (α := ℝ) B)]
  let cap := fun x : List (Activity A k ι (4*B)) => win F k ι (2*B) ≤ shots F g x
  have hsum : 1 ≤ L.prob (R*B) cap + L.prob (R*B) (waiting g B) +
      L.prob (R*B) (fun x => 2*B < countA x) := by
    unfold Law.prob
    rw [← L.add, ← L.add, ← L.const (R*B) 1]
    apply L.mono
    intro x _
    by_cases hc : cap x
    · exact (le_add_of_nonneg_right (bit_nonneg _)).trans
        (le_add_of_nonneg_right (bit_nonneg _)) |>.trans' (by simp [bit,hc])
    by_cases hn : countA x ≤ 2*B
    · have hh : waiting g B x := ⟨hn,hc⟩
      simp [bit,hc,hh,not_lt.mpr hn]
    have hh : ¬ waiting g B x := fun h => hn h.1
    simp [bit,hc,hh,lt_of_not_ge hn]
  have ho : L.prob (R*B) (fun x => 2*B < countA x) ≤ 1/4 :=
    overflow_prob P _ hR hB
  change 1/2 ≤ L.prob (R*B) cap
  linarith only [hsum,hw,ho]

end LiouvilleProblem.Exterior
