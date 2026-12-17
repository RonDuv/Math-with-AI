import Return08.Green

/-! Square sums and a finite weighted bound for the triangle of Green kernels. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset
variable {G : Type} [Group G] {S : Finset G} {L l : ℝ}

/-- Common sum of squares of a Green row or column. -/
def mass (S : Finset G) (L : ℝ) : ℝ := ∑' x : G, (green S L 1 x)^2

lemma mass_sum (hm : Marking S) (hL : spectralRadius S < L) :
    HasSum (fun x => (green S L 1 x)^2) (mass S L) := by
  obtain ⟨l, hl, hlL⟩ := exists_between hL
  apply Summable.hasSum
  refine summable_of_sum_le (fun x => sq_nonneg _) (c := green S l 1 1 / (L-l)) ?_
  intro F
  rw [le_div_iff₀ (sub_pos.mpr hlL), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (sub_nonneg.mpr hlL.le))
    (green_compare hm hl hlL F 1 1)
  intro y _
  rw [sq, green_symm hm l y 1]
  exact mul_le_mul_of_nonneg_left (green_mono hm hl hlL 1 y) (green_pos hm hL _ _).le

lemma mass_pos (hm : Marking S) (hL : spectralRadius S < L) : 0 < mass S L :=
  (pow_pos (green_pos hm hL 1 1) 2).trans_le
    (term_le (mass_sum hm hL) (fun _ => sq_nonneg _) 1)

lemma row_sum (hm : Marking S) (hL : spectralRadius S < L) (a : G) :
    HasSum (fun x => (green S L a x)^2) (mass S L) := by
  apply (Equiv.mulLeft a).hasSum_iff.mp
  refine (mass_sum hm hL).congr_fun ?_
  intro x
  change (green S L a (a*x))^2 = _
  rw [← green_left S L a 1 x, mul_one]

lemma col_sum (hm : Marking S) (hL : spectralRadius S < L) (a : G) :
    HasSum (fun x => (green S L x a)^2) (mass S L) :=
  (row_sum hm hL a).congr_fun fun x => by rw [green_symm hm L x a]

def triangle (S : Finset G) (L : ℝ) (a b c : G) : ℝ :=
  green S L a b * green S L a c * green S L b c

private lemma schur_term {u v w f g : ℝ} (hw : 0 ≤ w) (hf : 0 < f) (hg : 0 < g) :
    2 * (u*v*w) ≤ u^2 / f * (w*g) + v^2 / g * (w*f) := by
  calc
    _ = (2 * (u*v))*w := by ring
    _ ≤ (u^2 / f * g + v^2 / g * f)*w := by
      apply mul_le_mul_of_nonneg_right _ hw
      field_simp
      nlinarith only [sq_nonneg (u*g - v*f)]
    _ = _ := by ring

/-- Schur's test on a finite square, with the Green column at the smaller
parameter as a positive weight. There is no boundary limit in this estimate. -/
lemma triangle_bound (hm : Marking S) (hl : spectralRadius S < l) (hlL : l < L)
    (F : Finset G) (a : G) :
    (L-l) * (∑ b ∈ F, ∑ c ∈ F, triangle S L a b c) ≤ mass S L := by
  have hL := hl.trans hlL
  let U := fun b c => (green S L a b)^2 / green S l b a *
    (green S L b c * green S l c a)
  have hrow (b : G) : (L-l) * (∑ c ∈ F, U b c) ≤ (green S L a b)^2 := by
    have hp := green_pos hm hl b a
    unfold U
    rw [← mul_sum, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (green_compare hm hl hlL F b a)
      (div_nonneg (sq_nonneg _) hp.le)).trans_eq (div_mul_cancel₀ _ hp.ne')
  have hsum : (L-l) * (∑ b ∈ F, ∑ c ∈ F, U b c) ≤ mass S L := by
    rw [mul_sum]
    exact (sum_le_sum (fun b _ => hrow b)).trans (fin_le (row_sum hm hL a)
      (fun _ => sq_nonneg _) F)
  have hpair (b c : G) : 2 * triangle S L a b c ≤ U b c + U c b := by
    unfold triangle U
    rw [green_symm hm L c b]
    exact schur_term (green_pos hm hL _ _).le (green_pos hm hl _ _) (green_pos hm hl _ _)
  have ht : 2 * (∑ b ∈ F, ∑ c ∈ F, triangle S L a b c) ≤
      ∑ b ∈ F, ∑ c ∈ F, (U b c + U c b) := by
    simp only [mul_sum]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => hpair _ _
  simp only [sum_add_distrib] at ht
  rw [sum_comm (f := fun b c => U c b)] at ht
  linarith only [hsum, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hlL.le)]

/-- Keep only the pairs of times in t × t in the square of a Green row. -/
lemma finite_series_le_mass (hm : Marking S) (hL : spectralRadius S < L)
    (t : Finset ℕ) :
    (∑ n ∈ t, ∑ m ∈ t, returnProb S (n+m) / L ^ (n+m+2)) ≤ mass S L := by
  have hp := (radius_pos hm).trans hL
  let w := fun n x => walk S n 1 x / L^(n+1)
  let a := fun n m => returnProb S (n+m) / L^(n+m+2)
  have dot (n m : ℕ) : HasSum (fun x => w n x * w m x) (a n m) := by
    unfold a
    rw [show n+m+2=n+1+(m+1) by omega, pow_add]
    refine ((walk_dot hm n m 1).div_const _).congr_fun ?_
    intro x
    exact div_mul_div_comm _ _ _ _
  have hrow (n : ℕ) := hasSum_sum (s := t) (f := fun m x => w n x * w m x)
    (a := a n) fun m _ => dot n m
  have htot := hasSum_sum (s := t) (f := fun n x => ∑ m ∈ t, w n x * w m x)
    (a := fun n => ∑ m ∈ t, a n m) fun n _ => hrow n
  refine hasSum_le ?_ htot (mass_sum hm hL)
  intro x
  have hw (n : ℕ) : 0 ≤ w n x := div_nonneg (walk_nonneg hm _ _ _) (by positivity)
  simp only [← mul_sum, ← sum_mul, ← sq]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => hw _))
    (fin_le (green_series hm hL 1 x) hw t) _

omit [Group G] in
lemma summable_product {u v : G → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hs : Summable (fun x => (u x)^2)) (ht : Summable (fun x => (v x)^2)) :
    Summable (fun x => u x * v x) := by
  refine (hs.add ht).of_nonneg_of_le (fun x => mul_nonneg (hu x) (hv x)) ?_
  intro x
  nlinarith only [two_mul_le_add_sq (u x) (v x), mul_nonneg (hu x) (hv x)]

end Return08
end
