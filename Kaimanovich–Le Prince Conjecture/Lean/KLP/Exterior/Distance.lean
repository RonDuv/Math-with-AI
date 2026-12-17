import KLP.Exterior.Good
import KLP.Exterior.Wedge

/-! The product projective sine distance and normalized expansion on flags. -/
open KLP.Haar Matrix
noncomputable section
namespace KLP.Exterior

def flagDist (k l : K) : ℝ := ∑ i : Index, distLine (frame i k) (frame i l)

theorem flagDist_nonneg (k l : K) : 0 ≤ flagDist k l :=
  Finset.sum_nonneg fun _ _ => distLine_nonneg _ _

theorem flagDist_le (k l : K) : flagDist k l ≤ 12 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    distLine_le_two (len_frame i k) (len_frame i l))).trans ?_
  norm_num [Index]

theorem flagDist_triangle (k l m : K) : flagDist k m ≤ flagDist k l + flagDist l m := by
  unfold flagDist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => distLine_triangle (len_frame i _) (len_frame i _) (len_frame i _)

theorem flagDist_symm (k l : K) : flagDist k l = flagDist l k :=
  Finset.sum_congr rfl fun _ _ => distLine_symm _ _

@[simp] theorem flagDist_self (k : K) : flagDist k k = 0 := by
  simp only [flagDist,distLine_self,Finset.sum_const_zero]

theorem flagDist_mul_left (k l m : K) : flagDist (k*l) (k*m) = flagDist l m := by
  unfold flagDist
  exact Finset.sum_congr rfl fun i _ => by
    rw [frame_mul,frame_mul,distLine_orthogonal (extMat_orthogonal i k)]

private theorem continuous_pair {ι α : Type} [Fintype ι] [TopologicalSpace α]
    {f : α → ι → ℝ} (hf : Continuous f) :
    Continuous (fun p : α × α => distLine (f p.1) (f p.2)) := by
  have h : Continuous (fun p : α × α => (f p.1,f p.2)) :=
    (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  have ht := (continuous_distLine (ι := ι)).comp h
  exact ht

theorem continuous_flagDist : Continuous (fun p : K × K => flagDist p.1 p.2) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_pair (continuous_frame i)

theorem distLine_le_flagDist (k l : K) (i : Index) :
    distLine (frame i k) (frame i l) ≤ flagDist k l :=
  Finset.single_le_sum (f := fun j => distLine (frame j k) (frame j l))
    (fun _ _ => distLine_nonneg _ _) (Finset.mem_univ _)

theorem abs_sub_flagDist_le (k l m : K) :
    |flagDist k m - flagDist l m| ≤ flagDist k l := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr (flagDist_triangle k l m),
    sub_le_iff_le_add.mpr ((flagDist_triangle l k m).trans_eq
      (congrArg (· + flagDist k m) (flagDist_symm _ _)))⟩

/-- Normalized exterior growth is 1-Lipschitz, uniformly in the matrix. -/
theorem expansion_lipschitz (g : G 7) (i : Index) (k l : K) :
    |Real.exp (sigma g k i - kappa g i) - Real.exp (sigma g l i - kappa g i)| ≤
      flagDist k l := by
  have h := abs_sub_len_mulVec_le (extMat i g) (Real.exp_pos _).le
    (len_ext_le g i) (len_frame i k) (len_frame i l)
  rw [len_frame_action,len_frame_action] at h
  rw [Real.exp_sub, Real.exp_sub, ← sub_div, abs_div, abs_of_pos (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (distLine_le_flagDist _ _ _) (Real.exp_pos _).le)

/-- At a good input the logarithmic growth has a uniform local bound. -/
theorem sigma_lipschitz_good {g : G 7} {k l : K} (hk : k ∈ good g)
    (hd : flagDist k l ≤ 1/4) (i : Index) :
    |sigma g k i - sigma g l i| ≤ 4 * flagDist k l := by
  let x := Real.exp (sigma g k i - kappa g i)
  let y := Real.exp (sigma g l i - kappa g i)
  have h : |x - y| ≤ flagDist k l := expansion_lipschitz g i k l
  have hx : 1/2 ≤ x := by
    have ht := hk i
    rw [← neg_le_neg_iff, neg_sub] at ht
    have he := Real.exp_le_exp.mpr ht
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),← one_div] at he
    exact he
  have hy : 1/4 ≤ y := by linarith [(abs_le.mp h).2]
  have hp : |Real.log x - Real.log y| ≤ 4 * flagDist k l := by
    rw [abs_sub_le_iff]
    have hp' (a b : ℝ) (ha : 0 < a) (hb : 1/4 ≤ b) (hab : a - b ≤ flagDist k l) :
        Real.log a - Real.log b ≤ 4 * flagDist k l := by
      have hb' : 0 < b := by linarith
      rw [← Real.log_div ha.ne' hb'.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos ha hb')).trans ?_
      rw [sub_le_iff_le_add,div_le_iff₀ hb']
      nlinarith [mul_le_mul_of_nonneg_left hb (flagDist_nonneg k l)]
    exact ⟨hp' _ _ (by linarith) hy (abs_sub_le_iff.mp h).1,
      hp' _ _ (by linarith) (by linarith) (abs_sub_le_iff.mp h).2⟩
  dsimp only [x, y] at hp
  rw [Real.log_exp,Real.log_exp,sub_sub_sub_cancel_right] at hp
  exact hp

end KLP.Exterior
