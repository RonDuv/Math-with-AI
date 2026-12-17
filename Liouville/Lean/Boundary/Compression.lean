import Boundary.Entropy

/-!
# A finite coding estimate for entropy

If a short record determines the observation except on a rare event, record
the whole word on that event. The proof compares the mass function with
two constant weights, one on the short list and one on the full list.
-/

open scoped BigOperators
open Finset Real
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Boundary
open Classical Bank

private theorem neg_log_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p * -log p ≤ p * -log q + q := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using hq.le
  have he := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [log_div hq.ne' hp.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at he
  linarith

private theorem card_weight (m : ℕ) (a : ℝ) (h : (m : ℝ) ≤ exp a) :
    (m : ℝ) * exp (-a) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact h

variable {A X : Type} [Fintype A] (P : Law A) (Z : List A → X) (n : ℕ)

theorem entropy_cross_upper (q : X → ℝ) (hq : ∀ x, 0 < q x) :
    entropy P Z n ≤ P.E n (fun l => -log (q (Z l))) + ∑ x ∈ outcomes Z n, q x := by
  rw [← entropy_sum _ _ _ (Subset.refl _),
    ← sum_mass_eq P Z n (Subset.refl _) (fun x => -log (q x)), ← sum_add_distrib]
  exact sum_le_sum fun x _ => neg_log_le (mass_nonneg _ _ _ x) (hq x)

theorem entropy_cover (bad : List A → Prop) (t : Finset X)
    {a b : ℝ} (ha : 0 ≤ a) (ht : (t.card : ℝ) ≤ exp a)
    (hw : ((outcomes Z n).card : ℝ) ≤ exp b)
    (hc : ∀ l, l.length = n → ¬ bad l → Z l ∈ t) :
    entropy P Z n ≤ a + b * P.prob n bad + 2 := by
  let q (x : X) := (if x ∈ t then exp (-a) else 0) + exp (-b)
  have qp (x : X) : 0 < q x := by unfold q; split <;> positivity
  refine (entropy_cross_upper P Z n q qp).trans (add_le_add ?_ ?_)
  · unfold Law.prob
    rw [← P.mul, ← P.const n a, ← P.add]
    apply P.mono
    intro l hl
    by_cases h : bad l
    · have he : exp (-b) ≤ q (Z l) := by unfold q; split <;> simp [(exp_pos _).le]
      have hz := log_le_log (exp_pos _) he
      rw [log_exp] at hz
      simp only [bit,h,ite_true,mul_one]
      linarith
    · have he : exp (-a) ≤ q (Z l) := by
        unfold q
        rw [ite_eq_left (hc _ hl h)]
        exact le_add_of_nonneg_right (exp_pos _).le
      have hz := log_le_log (exp_pos _) he
      rw [log_exp] at hz
      simp only [bit,h,ite_false,mul_zero,add_zero]
      linarith
  · unfold q
    rw [sum_add_distrib, sum_ite_mem, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hu : (((outcomes Z n ∩ t).card : ℕ) : ℝ) ≤ exp a :=
      le_trans (by exact_mod_cast card_le_card (inter_subset_right : outcomes Z n ∩ t ⊆ t)) ht
    linarith [card_weight _ _ hu, card_weight _ _ hw]

def goodSet (bad : List A → Prop) : Finset X :=
  (univ.filter fun w : Fin n → A => ¬ bad (List.ofFn w)).image fun w => Z (List.ofFn w)

theorem mem_goodSet (bad : List A → Prop) (l : List A) (hl : l.length = n) (h : ¬bad l) :
    Z l ∈ goodSet Z n bad := by
  subst n
  exact mem_image.mpr ⟨l.get,by simp [h],by simp⟩

theorem goodSet_witness (bad : List A → Prop) (x : X) (hx : x ∈ goodSet Z n bad) :
    ∃ l : List A, l.length = n ∧ ¬bad l ∧ Z l = x := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  exact ⟨_,List.length_ofFn,(mem_filter.mp hw).2,rfl⟩

/-- A finite list of bounded coordinates determines the observation on the
complement of the bad event. The coordinate and value types can be infinite. -/
theorem goodSet_card {I Y : Type} (bad : List A → Prop) (idx : Finset I) (val : Finset Y)
    (code : List A → I → Y)
    (hm : ∀ l, l.length = n → ¬bad l → ∀ i ∈ idx, code l i ∈ val)
    (hd : ∀ l r, l.length = n → r.length = n → ¬bad l → ¬bad r →
      (∀ i ∈ idx, code l i = code r i) → Z l = Z r) :
    (goodSet Z n bad).card ≤ val.card ^ idx.card := by
  let T := goodSet Z n bad
  choose w hw using fun x : T => goodSet_witness Z n bad x.val x.property
  let F (x : T) (i : idx) : val :=
    ⟨code (w x) i.val, hm _ (hw x).1 (hw x).2.1 _ i.property⟩
  have hf : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    rw [← (hw x).2.2, ← (hw y).2.2]
    exact hd _ _ (hw x).1 (hw y).1 (hw x).2.1 (hw y).2.1
      fun i hi => congrArg Subtype.val (congrFun h ⟨i,hi⟩)
  simpa only [T,Fintype.card_coe,Fintype.card_fun] using Fintype.card_le_of_injective F hf

theorem outcomes_card : (outcomes Z n).card ≤ Fintype.card A ^ n := by
  unfold outcomes
  refine card_image_le.trans ?_
  simp

theorem entropy_code {I Y : Type} (bad : List A → Prop) (idx : Finset I) (val : Finset Y)
    (code : List A → I → Y)
    (hm : ∀ l, l.length = n → ¬bad l → ∀ i ∈ idx, code l i ∈ val)
    (hd : ∀ l r, l.length = n → r.length = n → ¬bad l → ¬bad r →
      (∀ i ∈ idx, code l i = code r i) → Z l = Z r)
    {a b : ℝ} (ha : 0 ≤ a) (ht : ((val.card ^ idx.card : ℕ) : ℝ) ≤ exp a)
    (hw : ((Fintype.card A ^ n : ℕ) : ℝ) ≤ exp b) :
    entropy P Z n ≤ a + b * P.prob n bad + 2 := by
  refine entropy_cover P Z n bad (goodSet Z n bad) ha ?_ ?_ (mem_goodSet Z n bad)
  · exact (Nat.cast_le.mpr (goodSet_card Z n bad idx val code hm hd)).trans ht
  · exact (Nat.cast_le.mpr (outcomes_card Z n)).trans hw

end LiouvilleProblem.Boundary
