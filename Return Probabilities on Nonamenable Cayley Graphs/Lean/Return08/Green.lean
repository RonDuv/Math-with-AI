import Return08.Walk

/-! Positive Green kernels. The comparison argument uses finite partial
sums, including when the inhomogeneous term is supported on several sites. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset Filter Topology
variable {G : Type} [Group G] {S : Finset G} {L l : ℝ}

/-- Green kernel at the real parameter L, above the return radius. -/
def green (S : Finset G) (L : ℝ) (x y : G) : ℝ :=
  ∑' n : ℕ, walk S n x y / L ^ (n+1)

def part (S : Finset G) (L : ℝ) (N : ℕ) (x y : G) : ℝ :=
  ∑ n ∈ range N, walk S n x y / L ^ (n+1)

lemma green_series (hm : Marking S) (hL : spectralRadius S < L) (x y : G) :
    HasSum (fun n => walk S n x y / L ^ (n+1)) (green S L x y) := by
  have hp := (radius_pos hm).trans hL
  have hg := summable_geometric_of_lt_one (div_nonneg (radius_pos hm).le hp.le)
    ((div_lt_one hp).mpr hL)
  apply Summable.hasSum
  refine (hg.div_const L).of_nonneg_of_le
    (fun n => div_nonneg (walk_nonneg hm _ _ _) (by positivity)) ?_
  intro n
  simp only [div_pow, ← div_mul_eq_div_div, pow_succ]
  exact div_le_div_of_nonneg_right (walk_bound hm n x y) (by positivity)

lemma green_pos (hm : Marking S) (hL : spectralRadius S < L) (x y : G) :
    0 < green S L x y := by
  have hp := (radius_pos hm).trans hL
  obtain ⟨n, hn⟩ := walk_reach hm x y
  exact (div_pos hn (pow_pos hp (n+1))).trans_le
    (term_le (green_series hm hL x y)
      (fun _ => div_nonneg (walk_nonneg hm _ _ _) (by positivity)) n)

lemma green_symm (hm : Marking S) (L : ℝ) (x y : G) :
    green S L x y = green S L y x := by
  exact tsum_congr fun n => by rw [walk_symm hm n]

lemma green_left (S : Finset G) (L : ℝ) (a x y : G) :
    green S L (a*x) (a*y) = green S L x y := by
  simp [green, walk, mul_assoc]

lemma green_diag (S : Finset G) (L : ℝ) (x : G) :
    green S L x x = green S L 1 1 := by simp [green, walk_diag]

lemma green_mono (hm : Marking S) (hl : spectralRadius S < l) (hlL : l < L)
    (x y : G) : green S L x y ≤ green S l x y := by
  have hp := (radius_pos hm).trans hl
  exact hasSum_le (fun n => div_le_div_of_nonneg_left (walk_nonneg hm n x y)
    (pow_pos hp _) (pow_le_pow_left₀ hp.le hlL.le _))
    (green_series hm (hl.trans hlL) x y) (green_series hm hl x y)

lemma part_lim (hm : Marking S) (hL : spectralRadius S < L) (x y : G) :
    Tendsto (fun N => part S L N x y) atTop (𝓝 (green S L x y)) :=
  (green_series hm hL x y).tendsto_sum_nat

lemma part_le (hm : Marking S) (hL : spectralRadius S < L) (N : ℕ) (x y : G) :
    part S L N x y ≤ green S L x y := by
  have hp := (radius_pos hm).trans hL
  exact fin_le (green_series hm hL x y)
    (fun _ => div_nonneg (walk_nonneg hm _ _ _) (by positivity)) (range N)

lemma part_step (hm : Marking S) (hL : spectralRadius S < L) (N : ℕ) (x y : G) :
    (S.card : ℝ) * L * part S L (N+1) x y =
      (∑ s ∈ S, part S L N (x*s) y) + S.card * walk S 0 x y := by
  have hp := (radius_pos hm).trans hL
  have hd := degree_pos hm
  unfold part
  rw [sum_range_succ', mul_add, mul_sum, sum_comm (s := S) (t := range N)]
  congr 1
  · refine sum_congr rfl ?_
    intro n _
    rw [walk_step]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [pow_succ L (n+1)]
    field_simp
  · simp only [zero_add, pow_one]
    field_simp

lemma green_eq (hm : Marking S) (hL : spectralRadius S < L) (x y : G) :
    (S.card : ℝ) * L * green S L x y =
      (∑ s ∈ S, green S L (x*s) y) + S.card * walk S 0 x y := by
  have ht := ((part_lim hm hL x y).comp (tendsto_add_atTop_nat 1)).const_mul
    ((S.card : ℝ)*L)
  have hs := tendsto_finsetSum (f := fun s N => part S L N (x*s) y)
    (a := fun s => green S L (x*s) y) S fun s _ => part_lim hm hL (x*s) y
  refine tendsto_nhds_unique ht ?_
  simp only [Function.comp_def, part_step hm hL]
  exact hs.add tendsto_const_nhds

lemma green_sum (hm : Marking S) (hL : spectralRadius S < L) (x y : G) :
    ∑ s ∈ S, green S L (x*s) y ≤ (S.card : ℝ) * L * green S L x y := by
  rw [green_eq hm hL]
  exact le_add_of_nonneg_right (mul_nonneg (degree_pos hm).le (walk_nonneg hm _ _ _))

lemma green_neighbor (hm : Marking S) (hL : spectralRadius S < L) {s : G} (hs : s ∈ S)
    (x y : G) : green S L (x*s) y ≤ (S.card : ℝ) * L * green S L x y :=
  (single_le_sum (f := fun t => green S L (x*t) y)
    (fun _ _ => (green_pos hm hL _ _).le) hs).trans (green_sum hm hL x y)

/-- Stop comparison at the middle vertex. At all other sites, the
truncated column has no source term and the right side is a supersolution. -/
lemma part_hit (hm : Marking S) (hL : spectralRadius S < L)
    (N : ℕ) (x z b : G) :
    part S L N x z * green S L z b ≤ green S L x b * green S L 1 1 := by
  induction N generalizing x with
  | zero =>
    simp only [part, range_zero, sum_empty, zero_mul]
    exact mul_nonneg (green_pos hm hL _ _).le (green_pos hm hL _ _).le
  | succ N ih =>
    by_cases hx : x = z
    · subst x
      rw [mul_comm (part S L _ _ _), ← green_diag S L z]
      exact mul_le_mul_of_nonneg_left (part_le hm hL _ _ _) (green_pos hm hL _ _).le
    have hp := mul_pos (degree_pos hm) ((radius_pos hm).trans hL)
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← mul_assoc, part_step hm hL, walk_zero, ite_eq_right hx, mul_zero, add_zero,
      sum_mul, ← mul_assoc]
    refine (sum_le_sum (fun s _ => ih (x*s))).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (green_sum hm hL x b) (green_pos hm hL _ _).le

lemma three_point (hm : Marking S) (hL : spectralRadius S < L) (x z b : G) :
    green S L x z * green S L z b ≤ green S L x b * green S L 1 1 :=
  le_of_tendsto' ((part_lim hm hL x z).mul_const (green S L z b))
    (fun N => part_hit hm hL N x z b)

/-- The unnormalized killed column at a neighbor has sum over the
neighbors equal to the degree times the Green entry at that neighbor. -/
lemma neighbor_deficit (hm : Marking S) (hL : spectralRadius S < L)
    {s : G} (hs : s ∈ S) : green S L 1 1 - green S L 1 s ≤ (S.card : ℝ) := by
  let M := green S L 1 1
  let t := green S L 1 s
  have hM : 0 < M := green_pos hm hL _ _
  have ht : 0 < t := green_pos hm hL _ _
  have hs' : (1 : G) ≠ s := by intro e; exact hm.2.1 (e.symm ▸ hs)
  have hsum :
      ∑ y ∈ S, (green S L y s * M - green S L y 1 * t) = S.card * t := by
    have h1 := green_eq hm hL 1 1
    have h2 := green_eq hm hL 1 s
    simp [walk_zero, hs'] at h1 h2
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, ← h2,
      eq_sub_of_add_eq h1.symm]
    unfold M t
    ring
  have hterm := single_le_sum
    (f := fun y => green S L y s * M - green S L y 1 * t)
    (fun y _ => sub_nonneg.mpr (three_point hm hL y 1 s)) hs
  rw [hsum, green_diag S L s, green_symm hm L s 1] at hterm
  change M*M - t*t ≤ (S.card : ℝ)*t at hterm
  apply (mul_le_mul_iff_left₀ (add_pos hM ht)).mp
  change (M-t)*(M+t) ≤ (S.card : ℝ)*(M+t)
  nlinarith only [hterm, mul_pos (degree_pos hm) hM]

lemma diagonal_bound (hm : Marking S) (hL : spectralRadius S < L) :
    (1-L) * green S L 1 1 ≤ (S.card : ℝ) - 1 := by
  have hd := degree_pos hm
  have h := sum_le_sum (s := S) (f := fun s => green S L 1 1 - green S L 1 s)
    (g := fun _ => (S.card : ℝ)) (fun _ hs => neighbor_deficit hm hL hs)
  have h1 := green_eq hm hL 1 1
  simp [walk_zero] at h1
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, green_symm hm L 1] at h
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [h, h1]

/-- An elementary comparison principle for finite source sets. -/
lemma part_compare (hm : Marking S) (hL : spectralRadius S < L)
    (f h : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x)
    (hs : ∀ x, (∑ s ∈ S, f (x*s)) + S.card * h x ≤ S.card * L * f x)
    (F : Finset G) (N : ℕ) (x : G) :
    ∑ y ∈ F, part S L N x y * h y ≤ f x := by
  induction N generalizing x with
  | zero => simpa [part] using hf x
  | succ N ih =>
    have hp := mul_pos (degree_pos hm) ((radius_pos hm).trans hL)
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_sum]
    simp only [← mul_assoc, part_step hm hL, add_mul, sum_add_distrib, sum_mul]
    rw [sum_comm]
    refine le_trans (add_le_add (sum_le_sum (fun s _ => ih (x*s))) ?_) (hs x)
    simp only [walk_zero, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul, sum_ite_eq]
    apply mul_le_mul_of_nonneg_left _ (degree_pos hm).le
    split
    · exact le_rfl
    · exact hh _

lemma green_compare (hm : Marking S) (hl : spectralRadius S < l) (hlL : l < L)
    (F : Finset G) (x a : G) :
    (L-l) * ∑ y ∈ F, green S L x y * green S l y a ≤ green S l x a := by
  have hL := hl.trans hlL
  let f := fun y => green S l y a
  have hf : ∀ y, 0 ≤ f y := fun _ => (green_pos hm hl _ _).le
  have hs : ∀ y, (∑ s ∈ S, f (y*s)) + S.card * ((L-l) * f y) ≤ S.card * L * f y := by
    intro y
    unfold f
    linarith only [green_sum hm hl y a]
  have ht := tendsto_finsetSum (f := fun y N => part S L N x y * f y)
    (a := fun y => green S L x y * f y) F fun y _ => (part_lim hm hL x y).mul_const (f y)
  apply le_of_tendsto' (ht.const_mul (L-l))
  intro N
  have h := part_compare hm hL f (fun y => (L-l) * f y) hf
    (fun y => mul_nonneg (sub_nonneg.mpr hlL.le) (hf y)) hs F N x
  rw [mul_sum]
  exact le_trans (sum_le_sum (fun _ _ => le_of_eq (mul_left_comm _ _ _))) h

end Return08
end
