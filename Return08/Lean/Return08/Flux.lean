import Return08.Schur

/-! Discrete integration by parts for a pair of Green columns. We use
unweighted sums of directed steps, so a factor of the degree appears in
the divergence and both orientations are counted. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset
variable {G : Type} [Group G] {S : Finset G} {L : ℝ}

/-- An antisymmetric current from columns with poles a and b. -/
def current (S : Finset G) (L : ℝ) (a b x y : G) : ℝ :=
  green S L x b * green S L y a - green S L x a * green S L y b

lemma current_flip (S : Finset G) (L : ℝ) (a b x y : G) :
    current S L a b y x = -current S L a b x y := by
  unfold current
  ring

lemma divergence (hm : Marking S) (hL : spectralRadius S < L) (a b x : G) :
    ∑ s ∈ S, current S L a b x (x*s) =
      (S.card : ℝ) * (green S L x a * walk S 0 x b - green S L x b * walk S 0 x a) := by
  unfold current
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum,
    eq_sub_of_add_eq (green_eq hm hL x a).symm, eq_sub_of_add_eq (green_eq hm hL x b).symm]
  ring

/-- Reverse each step. The summability assumption concerns the signed
terms before regrouping by their tails. -/
lemma reverse_steps (hm : Marking S) (F : G → G → ℝ)
    (hf : ∀ s ∈ S, Summable (fun x => F x (x*s))) {v : ℝ}
    (h : HasSum (fun x => ∑ s ∈ S, F x (x*s)) v) :
    HasSum (fun x => ∑ s ∈ S, F (x*s) x) v := by
  let p := fun s => ∑' x, F x (x*s)
  have hp (s : G) (hs : s ∈ S) : HasSum (fun x => F x (x*s)) (p s) := (hf s hs).hasSum
  have hv : v = ∑ s ∈ S, p s :=
    h.unique (hasSum_sum (f := fun s x => F x (x*s)) hp)
  have hinv : ∑ s ∈ S, p s = ∑ s ∈ S, p s⁻¹ := by
    refine sum_nbij' (·⁻¹) (·⁻¹) hm.2.2.1 hm.2.2.1
      (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
    intro s _
    rw [inv_inv]
  rw [hv, hinv]
  refine hasSum_sum (f := fun s x => F (x*s) x) (a := fun s => p s⁻¹) ?_
  intro s hs
  have ht := (Equiv.mulRight s).hasSum_iff.mpr (hp s⁻¹ (hm.2.2.1 s hs))
  exact ht.congr_fun fun x => by simp

private lemma signed_summable (hm : Marking S) (hL : spectralRadius S < L)
    (a b s : G) {φ : G → ℝ} (hp : ∀ x, 0 ≤ φ x) (hq : ∀ x, φ x ≤ 1) :
    Summable (fun x => current S L a b x (x*s) * φ x) := by
  have h (c e : G) : Summable (fun x => green S L x c * green S L (x*s) e * φ x) := by
    have ht : HasSum (fun x => (green S L (x*s) e)^2) (mass S L) :=
      (Equiv.mulRight s).hasSum_iff.mpr (col_sum hm hL e)
    have hv := summable_product (u := fun x => green S L x c)
      (v := fun x => green S L (x*s) e) (fun _ => (green_pos hm hL _ _).le)
      (fun _ => (green_pos hm hL _ _).le) (col_sum hm hL c).summable ht.summable
    have hnn (x : G) : 0 ≤ green S L x c * green S L (x*s) e :=
      mul_nonneg (green_pos hm hL _ _).le (green_pos hm hL _ _).le
    exact hv.of_nonneg_of_le (fun x => mul_nonneg (hnn x) (hp x))
      (fun x => mul_le_of_le_one_right (hnn x) (hq x))
  simp only [current, sub_mul]
  exact (h b a).sub (h a b)

private lemma source_sum (hm : Marking S) (hL : spectralRadius S < L)
    (a b : G) (φ : G → ℝ) :
    HasSum (fun x => ∑ s ∈ S, current S L a b x (x*s) * φ x)
      (S.card * green S L a b * φ b - S.card * green S L a b * φ a) := by
  refine ((hasSum_ite_eq b ((S.card : ℝ) * green S L a b * φ b)).sub
    (hasSum_ite_eq a ((S.card : ℝ) * green S L a b * φ a))).congr_fun ?_
  intro x
  rw [← sum_mul, divergence hm hL, mul_sub, sub_mul]
  congr 1
  · by_cases h : x = b
    · subst x
      simp [walk_zero, green_symm hm L b a]
    · simp [walk_zero, h]
  · by_cases h : x = a
    · subst x
      simp [walk_zero]
    · simp [walk_zero, h]

lemma flux_sum (hm : Marking S) (hL : spectralRadius S < L)
    (a b : G) {φ : G → ℝ} (hp : ∀ x, 0 ≤ φ x) (hq : ∀ x, φ x ≤ 1) :
    HasSum (fun x => ∑ s ∈ S, current S L a b x (x*s) * (φ (x*s) - φ x))
      (2 * S.card * green S L a b * (φ a - φ b)) := by
  have h := source_sum hm hL a b φ
  have hr := reverse_steps hm (fun x y => current S L a b x y * φ x)
    (fun s _ => signed_summable hm hL a b s hp hq) h
  let v := (S.card : ℝ) * green S L a b * φ b - S.card * green S L a b * φ a
  rw [show 2 * S.card * green S L a b * (φ a - φ b) = -v - v by unfold v; ring]
  refine (hr.neg.sub h).congr_fun ?_
  intro x
  simp only [mul_sub, sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro s _
  rw [current_flip S L a b (x*s) x, neg_mul]

end Return08
end
