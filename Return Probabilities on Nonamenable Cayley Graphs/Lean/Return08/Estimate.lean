import Return08.Energy
import Return08.Overlap

/-! Combining the upper and lower energy estimates. All four sums are
finite at the point where the two poles are moved inside the edge sum. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset Filter Topology
variable {G : Type} [Group G] {S : Finset G} {L l : ℝ}

private lemma energy_reorder (S : Finset G) (L : ℝ) (a : G) (X F : Finset G) :
    (∑ x ∈ X, ∑ s ∈ S, ∑ b ∈ F, ∑ c ∈ F, energy S L a b c x s) =
      ∑ b ∈ F, ∑ c ∈ F, ∑ x ∈ X, ∑ s ∈ S, energy S L a b c x s := by
  simp_rw [sum_comm (s := S) (t := F), sum_comm (s := X) (t := F)]

private lemma energy_finite (hm : Marking S) (hl : spectralRadius S < l)
    (hlL : l < L) (h1 : L ≤ 1) (a : G) (X F : Finset G) :
    (L-l) * (∑ x ∈ X, ∑ s ∈ S, ∑ b ∈ F, ∑ c ∈ F, energy S L a b c x s) ≤
      8 * (S.card : ℝ)^2 * (green S L 1 1)^2 * mass S L := by
  rw [energy_reorder]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun b _ => sum_le_sum fun c _ => energy_upper hm (hl.trans hlL) h1 a b c X))
    (sub_nonneg.mpr hlL.le)) ?_
  simp only [← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (triangle_bound hm hl hlL F a) (by positivity)

private lemma energy_limit (hm : Marking S) (hL : spectralRadius S < L) (a x s : G) :
    Tendsto (fun F : Finset G => ∑ b ∈ F, ∑ c ∈ F, energy S L a b c x s)
      atTop (𝓝 (currentSq S L a x (x*s) * mass S L)) := by
  have hJ : Tendsto (fun F : Finset G => ∑ b ∈ F, (current S L a b x (x*s))^2)
      atTop (𝓝 (currentSq S L a x (x*s))) := current_sq_sum hm hL a x (x*s)
  have hw : Tendsto (fun F : Finset G => ∑ c ∈ F, (green S L x c)^2)
      atTop (𝓝 (mass S L)) := row_sum hm hL x
  refine (hJ.mul hw).congr' (Eventually.of_forall ?_)
  intro F
  dsimp only [energy]
  rw [sum_mul]
  exact sum_congr rfl fun b _ => by rw [← sum_mul, mul_comm]

lemma mass_cubic (hm : Marking S) (hl : spectralRadius S < l)
    (hlL : l < L) (h1 : L ≤ 1) (a : G) :
    (L-l) * ((S.card : ℝ) * (1-L) * (mass S L)^2 * mass S L) ≤
      8 * (S.card : ℝ)^2 * (green S L 1 1)^2 * mass S L := by
  have hL := hl.trans hlL
  have h := (col_sum hm hL a).mul_left ((S.card : ℝ) * (1-L) * (mass S L)^2)
  apply hasSum_le_of_sum_le (h.mul_left (L-l))
  intro X
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun x _ => energy_lower hm hL a x)) (sub_nonneg.mpr hlL.le)) ?_
  have ht := tendsto_finsetSum (f := fun x F => ∑ s ∈ S, ∑ b ∈ F, ∑ c ∈ F,
      energy S L a b c x s)
    (a := fun x => ∑ s ∈ S, currentSq S L a x (x*s) * mass S L) X
    (fun x _ => tendsto_finsetSum
      (f := fun s F => ∑ b ∈ F, ∑ c ∈ F, energy S L a b c x s)
      (a := fun s => currentSq S L a x (x*s) * mass S L) S
      (fun s _ => energy_limit hm hL a x s))
  exact le_of_tendsto' (ht.const_mul (L-l)) (energy_finite hm hl hlL h1 a X)

private lemma uniform_arithmetic {d r L M Q : ℝ}
    (hd : 0 < d) (hr : r < 1) (hL : r < L) (hcap : L ≤ (1+r)/2)
    (hM : 0 < M) (hQ : 0 < Q) (hdiag : (1-L)*M ≤ d-1)
    (h : (L-(r+L)/2) * (d*(1-L)*Q^2*Q) ≤ 8*d^2*M^2*Q) :
    (L-r)*Q^2 ≤ 128*d^3/(1-r)^3 := by
  have hδ := sub_pos.mpr hL
  have hgap := sub_pos.mpr hr
  have hb : 1-r ≤ 2*(1-L) := by linarith only [hcap]
  have hM' : (1-r)*M ≤ 2*d := by
    linarith only [hdiag, mul_le_mul_of_nonneg_right hb hM.le]
  have hc : (L-r)*(1-L)*Q^2 ≤ 16*d*M^2 := by
    apply (mul_le_mul_iff_right₀ (mul_pos hd hQ)).mp
    linarith only [h]
  have hc' : (L-r)*(1-r)*Q^2 ≤ 32*d*M^2 := by
    linarith only [hc, mul_le_mul_of_nonneg_left hb
      (mul_nonneg hδ.le (sq_nonneg Q))]
  rw [le_div_iff₀ (pow_pos hgap 3)]
  calc
    _ = (L-r)*(1-r)*Q^2 * (1-r)^2 := by ring
    _ ≤ 32*d*M^2 * (1-r)^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ = 32*d*((1-r)*M)^2 := by ring
    _ ≤ 32*d*(2*d)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos hgap hM).le hM' _) (by positivity)
    _ = _ := by ring

/-- Uniform estimate above the exact radius. No divergence assumption
or passage to a Green function at the endpoint is required. -/
theorem mass_bound (hm : Marking S) (hr : spectralRadius S < 1)
    (hL : spectralRadius S < L) (hcap : L ≤ (1 + spectralRadius S) / 2) :
    (L - spectralRadius S) * (mass S L)^2 ≤
      128 * (S.card : ℝ)^3 / (1 - spectralRadius S)^3 := by
  let l := (spectralRadius S + L)/2
  have hl : spectralRadius S < l := by unfold l; linarith only [hL]
  have hlL : l < L := by unfold l; linarith only [hL]
  have h1 : L ≤ 1 := by linarith only [hr, hcap]
  exact uniform_arithmetic (degree_pos hm) hr hL hcap (green_pos hm hL 1 1)
    (mass_pos hm hL) (diagonal_bound hm hL) (mass_cubic hm hl hlL h1 1)

lemma discounted_bound (hm : Marking S) (hr : spectralRadius S < 1)
    (L : ℝ) (hL : spectralRadius S < L) (hcap : L ≤ (1 + spectralRadius S) / 2)
    (t : Finset ℕ) :
    (L - spectralRadius S) *
        (∑ n ∈ t, ∑ m ∈ t, returnProb S (n+m) / L ^ (n+m+2)) ^ 2 ≤
      128 * (S.card : ℝ)^3 / (1 - spectralRadius S)^3 := by
  have hp := (radius_pos hm).trans hL
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ?_ (finite_series_le_mass hm hL t) _) (sub_nonneg.mpr hL.le))
    (mass_bound hm hr hL hcap)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    div_nonneg (prob_interval hm _ 1).1 (by positivity)

end Return08
end
