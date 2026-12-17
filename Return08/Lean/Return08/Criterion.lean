import Return08.Expansion

/-! From positive edge expansion to a return gap. For a possibly
periodic walk we apply coarea to the sum of two consecutive squared rows. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset
variable {G : Type} [Group G] {S : Finset G}

private lemma walk_finite (hm : Marking S) (n : ℕ) :
    ∃ F : Finset G, ∀ x ∉ F, walk S n 1 x = 0 := by
  induction n with
  | zero =>
    refine ⟨{1}, ?_⟩
    intro x hx
    have h : x ≠ 1 := by simpa using hx
    simp [walk_zero, Ne.symm h]
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨S.biUnion fun s => F.image fun y => y*s⁻¹, ?_⟩
    intro x hx
    rw [walk_last hm, sum_eq_zero, zero_div]
    intro s hs
    apply hF
    intro h
    exact hx (mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨x*s, h, by simp⟩⟩)

private lemma sum_cross (hm : Marking S) (i j : ℕ) :
    HasSum (fun x => ∑ s ∈ S, walk S i 1 x * walk S j 1 (x*s))
      ((S.card : ℝ) * returnProb S (i+(j+1))) := by
  refine ((walk_dot hm i (j+1) 1).mul_left (S.card : ℝ)).congr_fun ?_
  intro x
  rw [← mul_sum, walk_last hm]
  have hd := degree_pos hm
  field_simp

private lemma sum_neighbor {w : G → ℝ} {W : ℝ} (h : HasSum w W) (S : Finset G) :
    HasSum (fun x => ∑ s ∈ S, w (x*s)) ((S.card : ℝ) * W) := by
  have h' (s : G) : HasSum (fun x => w (x*s)) W := (Equiv.mulRight s).hasSum_iff.mpr h
  simpa only [sum_const, nsmul_eq_mul] using
    hasSum_sum (s := S) (f := fun s x => w (x*s)) (a := fun _ => W) (fun s _ => h' s)

private lemma paired_diff (a b u v t : ℝ) :
    t * max ((a^2 + b^2) - (u^2 + v^2)) 0 ≤
      (t^2+1) * ((a^2+b^2) + (u^2+v^2)) - 2 * (a*v + b*u) := by
  have h (i j : ℝ) : t * (i^2 - j^2) ≤ t^2 * (i^2+j^2) + (i-j)^2 := by
    linarith only [sq_nonneg (t*(i+j)-(i-j)), sq_nonneg (t*(i-j)), sq_nonneg (i-j)]
  rcases le_total 0 ((a^2+b^2) - (u^2+v^2)) with hp | hn
  · rw [max_eq_left hp]
    linarith only [h a v, h b u]
  · rw [max_eq_right hn]
    linarith only [sq_nonneg (a-v), sq_nonneg (b-u), sq_nonneg (t*a),
      sq_nonneg (t*b), sq_nonneg (t*u), sq_nonneg (t*v)]

private lemma paired_sum (S : Finset G) (g h : G → ℝ) (t : ℝ) (x : G) :
    t * (∑ s ∈ S, max ((g x ^ 2 + h x ^ 2) - (g (x*s)^2 + h (x*s)^2)) 0) ≤
      (t^2+1) * (S.card * (g x ^ 2 + h x ^ 2) +
        ∑ s ∈ S, (g (x*s)^2 + h (x*s)^2)) -
      2 * ((∑ s ∈ S, g x * h (x*s)) + ∑ s ∈ S, h x * g (x*s)) := by
  have hs := sum_le_sum (s := S) fun s _ => paired_diff (g x) (h x) (g (x*s)) (h (x*s)) t
  rw [mul_add (S.card : ℝ)]
  simpa only [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] using hs

private lemma weigh_coarea {c t W Z : ℝ} (ht : 0 ≤ t)
    (hb : ∀ F : Finset G, c * (F.card : ℝ) ≤ boundary S F)
    (w z : G → ℝ) (hw : ∀ x, 0 ≤ w x) (F : Finset G) (hF : ∀ x ∉ F, w x = 0)
    (hw' : HasSum w W) (hz : HasSum z Z)
    (h : ∀ x, t * (∑ s ∈ S, max (w x - w (x*s)) 0) ≤ z x) :
    t * (c * W) ≤ Z := by
  have heq : W = ∑ x ∈ F, w x := hw'.unique (hasSum_sum_of_ne_finset_zero hF)
  have hn (x : G) : 0 ≤ z x :=
    (mul_nonneg ht (sum_nonneg (fun _ _ => le_max_right _ _))).trans (h x)
  rw [heq]
  refine (mul_le_mul_of_nonneg_left (coarea hb F w hw hF) ht).trans ?_
  rw [mul_sum]
  exact (sum_le_sum (fun x _ => h x)).trans (fin_le hz hn F)

private lemma paired_walk (hm : Marking S) {c t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ F : Finset G, c * (F.card : ℝ) ≤ boundary S F) (n : ℕ) :
    t * (c * (returnProb S (n+n) + returnProb S (n+1+(n+1)))) ≤
      2 * S.card * t^2 * (returnProb S (n+n) + returnProb S (n+1+(n+1))) +
      2 * S.card * (returnProb S (n+n) - returnProb S (n+1+(n+1))) := by
  let g := walk S n 1
  let h := walk S (n+1) 1
  let w := fun x => (g x)^2 + (h x)^2
  have hw : HasSum w (returnProb S (n+n) + returnProb S (n+1+(n+1))) :=
    ((walk_dot hm n n 1).add (walk_dot hm (n+1) (n+1) 1)).congr_fun
      fun x => by simp only [w, g, h, sq]
  obtain ⟨A,hA⟩ := walk_finite hm n
  obtain ⟨B,hB⟩ := walk_finite hm (n+1)
  have hF : ∀ x ∉ A ∪ B, w x = 0 := by
    intro x hx
    simp only [mem_union, not_or] at hx
    simp [w, g, h, hA x hx.1, hB x hx.2]
  have hc := sum_cross hm n (n+1)
  rw [show n+(n+1+1) = n+1+(n+1) by omega] at hc
  have hz := (((hw.mul_left (S.card : ℝ)).add (sum_neighbor hw S)).mul_left
    (t^2+1)).sub ((hc.add (sum_cross hm (n+1) n)).mul_left 2)
  have hr := weigh_coarea ht hb w _ (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (A ∪ B) hF hw hz (paired_sum S g h t)
  linarith only [hr]

/-- The direct edge version of the spectral criterion, forward implication.
The simultaneous estimate for two times avoids any need to make the walk lazy. -/
lemma radius_of_expansion (hm : Marking S) (he : Nonamenable S) : spectralRadius S < 1 := by
  obtain ⟨c, hc, hb⟩ := he
  have hd := degree_pos hm
  let t := c / (4 * S.card)
  have ht : 0 < t := div_pos hc (by positivity)
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith only [hd, expansion_le_degree hb])
  have heq : c = 4 * S.card * t := by unfold t; field_simp
  let q := 1 - t^2/2
  have hq : 0 ≤ q := by unfold q; nlinarith only [ht', ht]
  have h1 : q < 1 := by unfold q; linarith only [pow_pos ht 2]
  have hstep (n : ℕ) : returnProb S (n+1+(n+1)) ≤ q^2 * returnProb S (n+n) := by
    have h := paired_walk hm ht.le hb n
    rw [heq] at h
    have hV : 0 ≤ returnProb S (n+1+(n+1)) := (prob_interval hm _ 1).1
    have hU : 0 ≤ returnProb S (n+n) := (prob_interval hm _ 1).1
    calc
      _ ≤ (1 - t^2) * returnProb S (n+n) := by
        apply (mul_le_mul_iff_right₀ hd).mp
        linarith only [h, mul_nonneg (mul_nonneg hd.le (sq_nonneg t)) hV]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hU
        unfold q
        linarith only [sq_nonneg (t^2)]
  have hpow (n : ℕ) : returnProb S (n+n) ≤ (q^n)^2 := by
    induction n with
    | zero => simp [return_zero]
    | succ n ih =>
      rw [pow_succ' q n, mul_pow]
      exact (hstep n).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
  have hrate : q ∈ Rates S := by
    refine ⟨hq, ?_⟩
    intro n
    refine le_of_sq_le_sq (le_trans ?_ (hpow n)) (pow_nonneg hq _)
    have hh := term_le (walk_dot hm n n 1)
      (fun x => mul_self_nonneg (walk S n 1 x)) 1
    simpa only [walk_diag, sq] using hh
  exact (csInf_le (rates_valid hm).2 hrate).trans_lt h1

/-- Kesten's criterion here uses edge expansion and the sharp return rate. -/
theorem nonamenable_iff (hm : Marking S) :
    Nonamenable S ↔ spectralRadius S < 1 :=
  ⟨radius_of_expansion hm, expansion_of_radius hm⟩

end Return08
end
