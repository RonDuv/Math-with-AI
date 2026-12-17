import OrderT.Slots
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intervals from a finitely generated ordered action

On the orbit of the base point we normalize weights given by the shortest
path distance in the graph of the generators and their inverses. Other orbits
receive zero weight. Prefix sums give the left endpoints of the intervals.
-/

set_option autoImplicit false

open Filter Topology
noncomputable section
namespace OrderT
namespace Weights

variable {A : Type} [LinearOrder A]
variable (e : A) (s : Fin 4 → Equiv.Perm A)

private def step (F : Finset A) (i : Fin 4) : Finset A :=
  F.image (s i) ∪ F.image (s i).symm

private def ball : ℕ → Finset A
  | 0 => {e}
  | n + 1 => let F := ball n; F ∪ Finset.univ.biUnion (step s F)

private lemma ball_mono : Monotone (ball e s) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ball]
  exact Finset.subset_union_left

private lemma ball_step {n : ℕ} {q : A} (hq : q ∈ ball e s n) (i : Fin 4) :
    s i q ∈ ball e s (n + 1) ∧ (s i)⁻¹ q ∈ ball e s (n + 1) := by
  rw [ball]
  constructor
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)⟩)

private lemma ball_card (n : ℕ) : (ball e s n).card ≤ 9 ^ n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    let F := ball e s n
    have hstep (i : Fin 4) (_ : i ∈ Finset.univ) : (step s F i).card ≤ F.card + F.card :=
      Finset.card_union_le _ _ |>.trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have h := Finset.card_biUnion_le_card_mul _ _ _ hstep
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [ball, pow_succ]
    apply (Finset.card_union_le _ _).trans
    exact (Nat.add_le_add le_rfl h).trans (by dsimp [F]; omega)

open scoped Classical

private def reachable (q : A) : Prop := ∃ n, q ∈ ball e s n

private def level (q : A) : ℕ :=
  if h : reachable e s q then Nat.find h else 0

private lemma in_ball {q : A} (h : reachable e s q) : q ∈ ball e s (level e s q) := by
  rw [level, dite_eq_left h]
  exact Nat.find_spec h

private lemma level_le {q : A} {n : ℕ} (hq : q ∈ ball e s n) :
    level e s q ≤ n := by
  have h : reachable e s q := ⟨n, hq⟩
  rw [level, dite_eq_left h]
  exact Nat.find_min' h hq

private lemma base_mem : e ∈ ball e s 0 := by simp [ball]

private lemma base_level : level e s e = 0 :=
  Nat.eq_zero_of_le_zero (level_le e s (base_mem e s))

private lemma step_back {n : ℕ} {q : A} (i : Fin 4) (hq : s i q ∈ ball e s n) :
    q ∈ ball e s (n + 1) := by
  simpa using (ball_step e s hq i).2

private lemma reachable_step (i : Fin 4) (q : A) :
    reachable e s (s i q) ↔ reachable e s q := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, step_back e s i hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (ball_step e s hn i).1⟩

private lemma level_step (i : Fin 4) (q : A) :
    level e s (s i q) ≤ level e s q + 1 ∧ level e s q ≤ level e s (s i q) + 1 := by
  by_cases h : reachable e s q
  · have h' := (reachable_step e s i q).mpr h
    exact ⟨level_le e s (ball_step e s (in_ball e s h) i).1,
      level_le e s (step_back e s i (in_ball e s h'))⟩
  · have h' := mt (reachable_step e s i q).mp h
    simp only [level, dite_eq_right h, dite_eq_right h', Nat.zero_le, and_self]

private lemma level_reach (ha : Function.Injective fun j : ℕ => (s 0 ^ j) e) (n : ℕ) :
    ∃ j : ℕ, level e s ((s 0 ^ j) e) = n := by
  let f : ℕ → A := fun j => (s 0 ^ j) e
  have hstep (j : ℕ) : f (j + 1) = s 0 (f j) := by
    unfold f
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hr (j : ℕ) : reachable e s (f j) := by
    induction j with
    | zero => exact ⟨0, by simpa [f] using base_mem e s⟩
    | succ j ih => rw [hstep]; exact (reachable_step e s 0 _).mpr ih
  have hn : ∃ j, n ≤ level e s (f j) := by
    by_contra! h
    let F := ball e s n
    have hm (j) : f j ∈ F :=
      ball_mono e s (h j).le (in_ball e s (hr j))
    have hle : ((Finset.range (F.card + 1)).image f).card ≤ F.card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      exact hm j
    rw [Finset.card_image_of_injective _ ha, Finset.card_range] at hle
    exact Nat.not_succ_le_self _ hle
  have hl := Nat.find_spec hn
  refine ⟨Nat.find hn, le_antisymm ?_ hl⟩
  change level e s (f (Nat.find hn)) ≤ n
  cases hj : Nat.find hn with
  | zero =>
    simp [f, base_level]
  | succ j =>
    have hprev : ¬ n ≤ level e s (f j) := Nat.find_min hn (by omega)
    rw [hstep]
    exact (level_step e s 0 _).1.trans (Nat.lt_of_not_ge hprev)


private def raw (q : A) : ℝ :=
  if reachable e s q then (1 / 16 : ℝ) ^ level e s q else 0

private lemma raw_nonneg (q : A) : 0 ≤ raw e s q := by
  unfold raw
  split <;> positivity

private lemma raw_base : raw e s e = 1 := by
  have h : reachable e s e := ⟨0, base_mem e s⟩
  rw [raw, ite_eq_left h, base_level, pow_zero]

private lemma fiber_bound (F : Finset A) (hF : ∀ q ∈ F, reachable e s q) (n : ℕ) :
    ∑ q ∈ F with level e s q = n, raw e s q ≤ (9 / 16 : ℝ) ^ n := by
  let E := F.filter fun q => level e s q = n
  have hE : E ⊆ ball e s n := by
    intro q hq
    obtain ⟨hFq, hd⟩ := Finset.mem_filter.mp hq
    rw [← hd]
    exact in_ball e s (hF _ hFq)
  calc
    _ = ∑ _q ∈ E, (1 / 16 : ℝ) ^ n := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
      rw [raw, ite_eq_left (hF q hq), hd]
    _ ≤ (9 : ℝ) ^ n * (1 / 16 : ℝ) ^ n := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_le_card hE).trans (ball_card e s n)
    _ = _ := by rw [← mul_pow]; norm_num

private lemma raw_summable : Summable (raw e s) := by
  let u : ℕ → ℝ := fun n => (9 / 16 : ℝ) ^ n
  have hu : Summable u := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply summable_of_sum_le (c := ∑' n, u n) (raw_nonneg e s)
  intro F
  let E := F.filter (reachable e s)
  have hE (q) (hq : q ∈ E) : reachable e s q := (Finset.mem_filter.mp hq).2
  have heq : ∑ q ∈ E, raw e s q = ∑ q ∈ F, raw e s q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hn
    have h : ¬ reachable e s q := fun hr => hn (Finset.mem_filter.mpr ⟨hq, hr⟩)
    rw [raw, ite_eq_right h]
  let N := E.image (level e s)
  have hm (q) (hq : q ∈ E) : level e s q ∈ N := Finset.mem_image_of_mem _ hq
  rw [← heq, ← Finset.sum_fiberwise_of_maps_to hm]
  exact (Finset.sum_le_sum fun n _ => fiber_bound e s E hE n).trans
    (hu.sum_le_tsum N fun n _ => by positivity)

private def mass : ℝ := ∑' q, raw e s q

private lemma mass_ge : 1 ≤ mass e s := by
  rw [← raw_base e s]
  exact (raw_summable e s).le_tsum e (fun q _ => raw_nonneg e s q)

private lemma mass_pos : 0 < mass e s := lt_of_lt_of_le zero_lt_one (mass_ge e s)

private def width (q : A) : ℝ := raw e s q / mass e s

private lemma width_nonneg (q : A) : 0 ≤ width e s q :=
  div_nonneg (raw_nonneg e s q) (mass_pos e s).le

private lemma width_base : 0 < width e s e := by
  rw [width, raw_base]
  exact div_pos zero_lt_one (mass_pos e s)

private lemma width_summable : Summable (width e s) := (raw_summable e s).div_const _

private lemma width_sum : ∑' q, width e s q = 1 := by
  unfold width
  rw [tsum_div_const]
  exact div_self (mass_pos e s).ne'

private lemma width_small (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ q, N ≤ level e s q → width e s q ≤ δ := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 16 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun q hq => ?_⟩
  apply (div_le_self (raw_nonneg e s q) (mass_ge e s)).trans
  unfold raw
  split
  · exact (hN _ hq).le
  · exact hδ.le

private lemma pow_ratio {m n : ℕ} (h : n ≤ m + 1) :
    (1 / 16 : ℝ) ^ m ≤ 16 * (1 / 16 : ℝ) ^ n := by
  have hle := pow_le_pow_of_le_one (a := (1 / 16 : ℝ)) (by norm_num) (by norm_num) h
  rw [pow_succ] at hle
  linarith only [hle]

private lemma width_ratio (i : Fin 4) (q : A) :
    width e s (s i q) ≤ 16 * width e s q ∧ width e s q ≤ 16 * width e s (s i q) := by
  unfold width raw
  by_cases h : reachable e s q
  · have h' := (reachable_step e s i q).mpr h
    simp only [ite_eq_left h, ite_eq_left h', ← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (pow_ratio (level_step e s i q).2) (mass_pos e s).le,
      div_le_div_of_nonneg_right (pow_ratio (level_step e s i q).1) (mass_pos e s).le⟩
  · have h' := mt (reachable_step e s i q).mp h
    simp [h, h']


section Prefix
variable {l : A → ℝ}

private def cut (l : A → ℝ) (P : A → Prop) [DecidablePred P] (q : A) : ℝ :=
  if P q then l q else 0

omit [LinearOrder A] in
private lemma cut_nonneg (hl : ∀ q, 0 ≤ l q) (P : A → Prop) [DecidablePred P] (q : A) :
    0 ≤ cut l P q := by
  unfold cut
  split
  · exact hl _
  · exact le_rfl

omit [LinearOrder A] in
private lemma cut_le (hl : ∀ q, 0 ≤ l q) (P : A → Prop) [DecidablePred P] (q : A) :
    cut l P q ≤ l q := by
  unfold cut
  split
  · exact le_rfl
  · exact hl _

omit [LinearOrder A] in
private lemma cut_sum (hl : ∀ q, 0 ≤ l q) (h : Summable l) (P : A → Prop) [DecidablePred P] :
    Summable (cut l P) :=
  h.of_nonneg_of_le (cut_nonneg hl P) (cut_le hl P)

private def start (l : A → ℝ) (q : A) : ℝ := ∑' r, cut l (· < q) r

private lemma start_nonneg (hl : ∀ q, 0 ≤ l q) (q : A) : 0 ≤ start l q :=
  tsum_nonneg (cut_nonneg hl _)

private lemma start_add (hl : ∀ q, 0 ≤ l q) (h : Summable l) (q : A) :
    start l q + l q = ∑' r, cut l (· ≤ q) r := by
  have he : ∑' r, cut l (· = q) r = l q := tsum_ite_eq q l
  calc
    _ = (∑' r, cut l (· < q) r) + ∑' r, cut l (· = q) r := by rw [he]; rfl
    _ = _ := by
      rw [← (cut_sum hl h (· < q)).tsum_add (cut_sum hl h (· = q))]
      apply tsum_congr
      intro r
      rcases lt_trichotomy r q with hr | rfl | hr
      · simp [cut, hr, hr.le, hr.ne]
      · simp [cut]
      · simp [cut, hr.not_ge, hr.not_gt, hr.ne']

private lemma right_le (hl : ∀ q, 0 ≤ l q) (h : Summable l)
    (h1 : ∑' r, l r = 1) (q : A) : start l q + l q ≤ 1 := by
  rw [start_add hl h, ← h1]
  exact (cut_sum hl h _).tsum_le_tsum (cut_le hl _) h

private lemma gap_eq (hl : ∀ q, 0 ≤ l q) (h : Summable l) {q p : A} (hqp : q < p) :
    start l p - (start l q + l q) = ∑' r, cut l (fun r => q < r ∧ r < p) r := by
  rw [start_add hl h q, start, ← (cut_sum hl h _).tsum_sub (cut_sum hl h _)]
  apply tsum_congr
  intro r
  by_cases hr : q < r
  · simp [cut, hr, hr.not_ge]
  · have hle := not_lt.mp hr
    simp [cut, hr, hle, hle.trans_lt hqp]

private lemma ordered (hl : ∀ q, 0 ≤ l q) (h : Summable l) {q p : A} (hqp : q < p) :
    start l q + l q ≤ start l p := by
  rw [← sub_nonneg, gap_eq hl h hqp]
  exact tsum_nonneg (cut_nonneg hl _)


private lemma gap_bound (hl : ∀ q, 0 ≤ l q) (h : Summable l)
    (f : Equiv.Perm A) (hf : StrictMono f)
    (hr : ∀ q, l (f q) ≤ 16 * l q ∧ l q ≤ 16 * l (f q))
    {q p : A} (hqp : q < p) :
    start l (f p) - (start l (f q) + l (f q)) ≤ 16 * (start l p - (start l q + l q)) ∧
    start l p - (start l q + l q) ≤ 16 * (start l (f p) - (start l (f q) + l (f q))) := by
  let L := cut l (fun r => q < r ∧ r < p)
  let R := cut l (fun r => f q < r ∧ r < f p)
  have hL : Summable L := cut_sum hl h _
  have hR : Summable (R ∘ f) := f.summable_iff.mpr (cut_sum hl h _)
  have hpt (r : A) : (R ∘ f) r ≤ 16 * L r ∧ L r ≤ 16 * (R ∘ f) r := by
    simp only [Function.comp_apply, L, R, cut, hf.lt_iff_lt]
    split
    · exact hr r
    · simp
  rw [gap_eq hl h (hf hqp), gap_eq hl h hqp, ← f.tsum_eq R]
  constructor
  · rw [← tsum_mul_left]
    exact hR.tsum_le_tsum (fun r => (hpt r).1) (hL.mul_left _)
  · rw [← tsum_mul_left]
    exact hL.tsum_le_tsum (fun r => (hpt r).2) (hR.mul_left _)

private lemma sum_le_right (hl : ∀ q, 0 ≤ l q) (h : Summable l)
    (F : Finset A) (p : A) (hF : ∀ q ∈ F, q ≤ p) :
    ∑ q ∈ F, l q ≤ start l p + l p := by
  rw [start_add hl h p]
  calc
    _ = ∑ q ∈ F, cut l (· ≤ p) q := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [cut, ite_eq_left (hF q hq)]
    _ ≤ _ := (cut_sum hl h _).sum_le_tsum _ (fun q _ => cut_nonneg hl _ q)

private lemma sum_le_one_sub (hl : ∀ q, 0 ≤ l q) (h : Summable l)
    (h1 : ∑' q, l q = 1) (F : Finset A) (p : A) (hF : ∀ q ∈ F, p ≤ q) :
    ∑ q ∈ F, l q ≤ 1 - start l p := by
  have he : 1 - start l p = ∑' q, cut l (p ≤ ·) q := by
    rw [← h1, start, ← h.tsum_sub (cut_sum hl h _)]
    apply tsum_congr
    intro q
    by_cases hq : q < p
    · simp [cut, hq, hq.not_ge]
    · simp [cut, hq, not_lt.mp hq]
  rw [he]
  calc
    _ = ∑ q ∈ F, cut l (p ≤ ·) q := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [cut, ite_eq_left (hF q hq)]
    _ ≤ _ := (cut_sum hl h _).sum_le_tsum _ (fun q _ => cut_nonneg hl _ q)


/-- Since finite subsums approach the total mass, the intervals leave no gap
of positive length. This argument also permits degenerate intervals. -/
private lemma dense (hl : ∀ q, 0 ≤ l q) (h : Summable l) (h1 : ∑' q, l q = 1)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : A, ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ |start l q + l q * u - t| < δ := by
  by_contra! hbad
  have hleft (q : A) (hq : start l q ≤ t) : start l q + l q ≤ t - δ := by
    by_cases he : start l q + l q ≤ t
    · have hle := hbad q 1 zero_le_one le_rfl
      rw [mul_one, abs_of_nonpos (sub_nonpos.mpr he)] at hle
      linarith only [hle]
    · have hp : 0 < l q := by linarith only [he, hq]
      have hu : (t - start l q) / l q ≤ 1 := by
        rw [div_le_iff₀ hp]
        linarith only [he]
      have hle := hbad q _ (div_nonneg (sub_nonneg.mpr hq) hp.le) hu
      rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel, sub_self, abs_zero] at hle
      exact (hδ.not_ge hle).elim
  have hright (q : A) (hq : ¬ start l q ≤ t) : t + δ ≤ start l q := by
    have hle := hbad q 0 le_rfl zero_le_one
    rw [mul_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hq))] at hle
    linarith only [hle]
  have hm : ∑' q, l q ≤ max (t - δ) 0 + max (1 - (t + δ)) 0 := by
    apply h.tsum_le_of_sum_le
    intro F
    let L := F.filter fun q => start l q ≤ t
    let R := F.filter fun q => ¬ start l q ≤ t
    rw [← Finset.sum_filter_add_sum_filter_not F (fun q => start l q ≤ t) l]
    apply add_le_add
    · by_cases hL : L.Nonempty
      · have hm := (Finset.mem_filter.mp (L.max'_mem hL)).2
        exact (sum_le_right hl h L _ (fun q hq => L.le_max' q hq)).trans
          ((hleft _ hm).trans (le_max_left _ _))
      · change ∑ q ∈ L, l q ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hL, Finset.sum_empty]
        exact le_max_right _ _
    · by_cases hR : R.Nonempty
      · have hm := (Finset.mem_filter.mp (R.min'_mem hR)).2
        exact (sum_le_one_sub hl h h1 R _ (fun q hq => R.min'_le q hq)).trans
          ((sub_le_sub_left (hright _ hm) _).trans (le_max_left _ _))
      · change ∑ q ∈ R, l q ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.sum_empty]
        exact le_max_right _ _
  rw [h1] at hm
  simp only [max_def] at hm
  split_ifs at hm <;> linarith only [hm, ht, ht', hδ]

end Prefix
end Weights
open Weights

/-- Four increasing permutations and a base point with an infinite forward
orbit under the first permutation give the required ordered intervals. -/
theorem slots_nonempty {A : Type} [LinearOrder A] (e : A) (s : Fin 4 → Equiv.Perm A)
    (hs : ∀ i, StrictMono (s i))
    (ha : Function.Injective fun j : ℕ => (s 0 ^ j) e) :
    Nonempty (Slots e s) := by
  have hl := width_nonneg e s
  have h := width_summable e s
  have h1 := width_sum e s
  exact ⟨{
    x := start (width e s)
    l := width e s
    d := level e s
    x_nonneg := start_nonneg hl
    l_nonneg := hl
    right_le := right_le hl h h1
    ordered := ordered hl h
    dense := dense hl h h1
    l_base := width_base e s
    d_base := base_level e s
    move := level_step e s
    reach := level_reach e s ha
    small := width_small e s
    ratio := width_ratio e s
    gap := fun i => gap_bound hl h (s i) (hs i) (width_ratio e s i)
  }⟩

end OrderT
