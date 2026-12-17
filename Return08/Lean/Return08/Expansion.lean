import Return08.Flux

/-! Graph nonamenability. Counts use outgoing steps from the finite set.
For a marking these are in bijection with the undirected boundary edges. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset
variable {G : Type} [Group G] {S : Finset G}

/-- Number of edges leaving F, as a real sum of indicators. -/
def boundary (S F : Finset G) : ℝ :=
  ∑ x ∈ F, ∑ s ∈ S, if x*s ∈ F then (0 : ℝ) else 1

/-- Positive edge expansion. The empty set gives a tautology. -/
def Nonamenable (S : Finset G) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ F : Finset G, c * (F.card : ℝ) ≤ boundary S F

lemma expansion_le_degree {c : ℝ} (hb : ∀ F : Finset G, c * (F.card : ℝ) ≤ boundary S F) :
    c ≤ S.card := by
  have h := hb {1}
  simp only [card_singleton, Nat.cast_one, mul_one, boundary, sum_singleton] at h
  exact h.trans ((sum_le_sum (g := fun _ => (1 : ℝ))
    (fun s _ => by split <;> simp)).trans_eq (by simp))

/-- Coarea by subtracting the minimum of a finite family of levels. -/
lemma coarea {c : ℝ} (hb : ∀ F : Finset G, c * (F.card : ℝ) ≤ boundary S F)
    (F : Finset G) (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) (hF : ∀ x ∉ F, w x = 0) :
    c * (∑ x ∈ F, w x) ≤ ∑ x ∈ F, ∑ s ∈ S, max (w x - w (x*s)) 0 := by
  induction F using Finset.strongInductionOn generalizing w with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | h
    · simp
    obtain ⟨z, hz, hmin⟩ := exists_min_image F w h
    let f := fun x => if x ∈ F then w x - w z else 0
    have hf (x : G) : 0 ≤ f x := by
      dsimp [f]
      split
      · exact sub_nonneg.mpr (hmin x ‹_›)
      · exact le_rfl
    have he (x : G) (hx : x ∉ F.erase z) : f x = 0 := by
      by_cases hxF : x ∈ F
      · have hxz : x = z := by
          by_contra hn
          exact hx (mem_erase.mpr ⟨hn, hxF⟩)
        simp [f, hxz]
      · simp [f, hxF]
    have hsub := ih (F.erase z) (erase_ssubset hz) f hf he
    have hsum : ∑ x ∈ F, w x = (∑ x ∈ F.erase z, f x) + F.card * w z := by
      rw [sum_subset (erase_subset z F) (fun x _ hx => he x hx)]
      conv_rhs => rhs; rw [← nsmul_eq_mul, ← sum_const]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => by simp [f, hx]
    have hed (x : G) (hx : x ∈ F) (s : G) :
        max (f x - f (x*s)) 0 + (if x*s ∈ F then 0 else 1) * w z =
          max (w x - w (x*s)) 0 := by
      by_cases hy : x*s ∈ F
      · simp [f, hx, hy]
      · have hm := sub_nonneg.mpr (hmin x hx)
        simp [f, hx, hy, hF _ hy, max_eq_left hm, max_eq_left (hw x)]
    rw [hsum, mul_add, ← mul_assoc]
    refine (add_le_add hsub (mul_le_mul_of_nonneg_right (hb F) (hw z))).trans ?_
    refine le_trans (add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (erase_subset z F) (fun _ _ _ =>
        sum_nonneg fun _ _ => le_max_right _ _)) _) ?_
    unfold boundary
    simp only [sum_mul, ← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun x hx => sum_congr rfl fun s _ => hed x hx s)

private lemma ratio_reverse (hm : Marking S) (F : Finset G)
    (R : G → G → ℝ) (hx : ∀ x ∉ F, ∀ y, R x y = 0) (hy : ∀ x ∉ F, ∀ y, R y x = 0) :
    (∑ x ∈ F, ∑ s ∈ S, R (x*s) x) = ∑ x ∈ F, ∑ s ∈ S, R x (x*s) := by
  have h₁ := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional G) (s := F)
    (f := fun x => ∑ s ∈ S, R x (x*s))
    (fun x h => sum_eq_zero (fun _ _ => hx x h _))
  have h₂ := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional G) (s := F)
    (f := fun x => ∑ s ∈ S, R (x*s) x)
    (fun x h => sum_eq_zero (fun _ _ => hy x h _))
  refine h₂.unique (reverse_steps hm R ?_ h₁)
  intro s _
  exact (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional G) (s := F) (f := fun x => R x (x*s))
    (fun x h => hx x h _)).summable

/-- A positive supersolution strictly below one yields a positive
isoperimetric constant, by pairing reciprocal ratios on internal edges. -/
lemma expansion_of_radius (hm : Marking S) (hr : spectralRadius S < 1) :
    Nonamenable S := by
  obtain ⟨L, hL, h1⟩ := exists_between hr
  refine ⟨(S.card : ℝ) * (1-L), mul_pos (degree_pos hm) (sub_pos.mpr h1), ?_⟩
  intro F
  let f := fun x => green S L x 1
  have hp (x : G) : 0 < f x := green_pos hm hL _ _
  let R := fun x y => if x ∈ F ∧ y ∈ F then f y / f x else 0
  have hrev := ratio_reverse hm F R (fun x hx y => by simp [R, hx])
    (fun x hx y => by simp [R, hx])
  have hrow (x : G) : ∑ s ∈ S, R x (x*s) ≤ S.card * L := by
    calc
      _ ≤ ∑ s ∈ S, f (x*s) / f x := by
        refine sum_le_sum ?_
        intro s _
        unfold R
        split
        · exact le_rfl
        · exact (div_pos (hp _) (hp _)).le
      _ = (∑ s ∈ S, f (x*s)) / f x := by simp only [div_eq_mul_inv, sum_mul]
      _ ≤ _ := (div_le_iff₀ (hp x)).mpr (green_sum hm hL x 1)
  have hle : (∑ x ∈ F, ∑ s ∈ S, R x (x*s)) ≤ F.card * (S.card * L) := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := F) (fun x _ => hrow x)
  have he (x : G) (hx : x ∈ F) (s : G) :
      (2 : ℝ) ≤ R x (x*s) + R (x*s) x + 2 * (if x*s ∈ F then 0 else 1) := by
    by_cases hy : x*s ∈ F
    · simp only [R, hx, hy, and_self, ite_true, mul_zero, add_zero]
      have hpx := hp x
      have hpy := hp (x*s)
      field_simp
      nlinarith only [sq_nonneg (f x - f (x*s))]
    · simp [R, hy]
  have hsum := sum_le_sum (s := F) (fun x hx => sum_le_sum (s := S) (fun s _ => he x hx s))
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, hrev] at hsum
  unfold boundary
  linarith only [hle, hsum]

end Return08
end
