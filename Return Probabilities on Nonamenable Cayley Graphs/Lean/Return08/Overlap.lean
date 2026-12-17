import Return08.Flux

/-! A lower bound from the overlaps of neighboring Green rows. We expand
the squared current at fixed x and y and sum over just one pole. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset
variable {G : Type} [Group G] {S : Finset G} {L : ℝ}

/-- Inner product of rows, computed using the counting measure. -/
def overlap (S : Finset G) (L : ℝ) (x y : G) : ℝ :=
  ∑' b, green S L x b * green S L y b

lemma overlap_sum (hm : Marking S) (hL : spectralRadius S < L) (x y : G) :
    HasSum (fun b => green S L x b * green S L y b) (overlap S L x y) :=
  (summable_product (u := green S L x) (v := green S L y)
    (fun _ => (green_pos hm hL _ _).le) (fun _ => (green_pos hm hL _ _).le)
    (row_sum hm hL x).summable (row_sum hm hL y).summable).hasSum

lemma overlap_nonneg (hm : Marking S) (hL : spectralRadius S < L) (x y : G) :
    0 ≤ overlap S L x y :=
  tsum_nonneg fun _ => mul_nonneg (green_pos hm hL _ _).le (green_pos hm hL _ _).le

lemma overlap_le (hm : Marking S) (hL : spectralRadius S < L) (x y : G) :
    overlap S L x y ≤ mass S L := by
  have h := hasSum_le (fun b => show 2 * (green S L x b * green S L y b) ≤
      (green S L x b)^2 + (green S L y b)^2 by
        simpa only [mul_assoc] using two_mul_le_add_sq (green S L x b) (green S L y b))
    ((overlap_sum hm hL x y).mul_left 2) ((row_sum hm hL x).add (row_sum hm hL y))
  linarith only [h]

lemma overlap_neighbors (hm : Marking S) (hL : spectralRadius S < L) (x : G) :
    ∑ s ∈ S, overlap S L x (x*s) ≤ (S.card : ℝ) * L * mass S L := by
  have hs := hasSum_sum (f := fun s b => green S L x b * green S L (x*s) b)
    (a := fun s => overlap S L x (x*s)) (s := S) (fun _ _ => overlap_sum hm hL _ _)
  refine hasSum_le ?_ hs ((row_sum hm hL x).mul_left (S.card * L))
  intro b
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (green_sum hm hL x b)
    (green_pos hm hL x b).le).trans_eq (by ring)

/-- The sum of squared currents over the second pole. -/
def currentSq (S : Finset G) (L : ℝ) (a x y : G) : ℝ :=
  (green S L y a)^2 * mass S L + (green S L x a)^2 * mass S L -
    (2 * green S L x a * green S L y a) * overlap S L x y

lemma current_sq_sum (hm : Marking S) (hL : spectralRadius S < L) (a x y : G) :
    HasSum (fun b => (current S L a b x y)^2) (currentSq S L a x y) := by
  have h := ((row_sum hm hL x).mul_left ((green S L y a)^2)).add
    ((row_sum hm hL y).mul_left ((green S L x a)^2))
  refine (h.sub ((overlap_sum hm hL x y).mul_left
    (2 * green S L x a * green S L y a))).congr_fun ?_
  intro b
  unfold current
  ring

lemma current_sq_lower (hm : Marking S) (hL : spectralRadius S < L) (a x y : G) :
    (green S L x a)^2 * (mass S L - overlap S L x y) ≤ currentSq S L a x y := by
  have h1 := mul_nonneg (sq_nonneg (green S L y a))
    (sub_nonneg.mpr (overlap_le hm hL x y))
  have h2 := mul_nonneg (sq_nonneg (green S L x a - green S L y a))
    (overlap_nonneg hm hL x y)
  unfold currentSq
  linarith only [h1, h2]

/-- Sum first over the two other poles, then all steps from x. -/
lemma energy_lower (hm : Marking S) (hL : spectralRadius S < L) (a x : G) :
    (S.card : ℝ) * (1-L) * (mass S L)^2 * (green S L x a)^2 ≤
      ∑ s ∈ S, currentSq S L a x (x*s) * mass S L := by
  have hq := (mass_pos hm hL).le
  calc
    _ = (green S L x a)^2 * (S.card * mass S L - S.card * L * mass S L) * mass S L := by
      ring
    _ ≤ (green S L x a)^2 * (S.card * mass S L -
        ∑ s ∈ S, overlap S L x (x*s)) * mass S L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (overlap_neighbors hm hL x) _) (sq_nonneg _)) hq
    _ = ∑ s ∈ S, ((green S L x a)^2 * (mass S L - overlap S L x (x*s))) * mass S L := by
      rw [← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_right (current_sq_lower hm hL _ _ _) hq

end Return08
end
