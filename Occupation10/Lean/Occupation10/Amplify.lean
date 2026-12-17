import Occupation10.Dilation
import Occupation10.Tensor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Displacement ball expansion gives a strict improvement in effective volume. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
noncomputable section
namespace Occupation10
variable {G : Type} [Group G] {S : Finset G}

private theorem exp_saving {B h t : ℝ} (hB : 0 < B) (hh : 0 ≤ h) (hht : h ≤ 1 - t^2/2)
    {n k : ℕ} (hk : 2 * B * n ≤ k * t^2) :
    B^n * h^k ≤ 1 := by
  have h1 : B ≤ Real.exp B := by linarith only [Real.add_one_le_exp B]
  have h2 : h ≤ Real.exp (-t^2/2) := by linarith only [Real.add_one_le_exp (-t^2/2), hht]
  calc
    _ ≤ (Real.exp B)^n * (Real.exp (-t^2/2))^k :=
      mul_le_mul (pow_le_pow_left₀ hB.le h1 _) (pow_le_pow_left₀ hh h2 _) (by positivity)
        (by positivity)
    _ ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
      linarith only [hk]

theorem high_power_sum {v : G →₀ ℝ} (hv : ∀ x, 0 ≤ v x) (hv1 : ‖v‖ = 1)
    {t B : ℝ} (ht : 0 < t) (hB : 0 < B) {k n : ℕ} (hk : 2 * B * n ≤ k * t^2)
    (hsmall : B^n * (dball v t).card ≤ 2 * (total v)^2) :
    B^n * (∑ x ∈ diffs v, corr v x ^ (k+1)) ≤ 3 * (total v)^2 := by
  have hpt (g : G) : B^n * corr v g ^ (k+1) ≤
      B^n * (if ‖rho g v - v‖ ≤ t then 1 else 0) + corr v g := by
    have h0 := corr_nonneg hv g
    have h1 := corr_le v g
    rw [hv1, one_pow] at h1
    split
    · exact (mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) (by positivity)).trans
        (le_add_of_nonneg_right h0)
    · rename_i hx
      have hlt : t^2 ≤ ‖rho g v - v‖^2 := pow_le_pow_left₀ ht.le (le_of_not_ge hx) _
      rw [corr_disp, hv1, one_pow] at hlt
      have ha := exp_saving hB h0 (show corr v g ≤ 1 - t^2/2 by linarith) hk
      rw [pow_succ, ← mul_assoc, mul_zero, zero_add]
      exact mul_le_of_le_one_left h0 ha
  have hsum := Finset.sum_le_sum (s := diffs v) (fun g _ => hpt g)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    sum_corr (Finset.Subset.refl _)] at hsum
  change _ * _ ≤ B^n * (dball v t).card + _ at hsum
  linarith only [hsum, hsmall]

private theorem square_le_exp (n : ℕ) (hn : 4 ≤ n) :
    (n:ℝ)^2 ≤ (2:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ, pow_succ (2:ℝ) n]
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n:ℝ)-2)]

private theorem large_scales (C : ℝ) :
    ∃ n : ℕ, 216 * (C * n + 2) ≤ (2:ℝ)^n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 4 (216 * (C+2)))
  have h4 : (4:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hC := (le_max_right _ _).trans_lt hn
  refine ⟨n, le_trans ?_ (square_le_exp n (by exact_mod_cast h4.le))⟩
  linarith only [mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg (α := ℝ) n), h4]

/-- Choose the power after the smoothing step. A smaller output energy allows
a larger tensor power without any increase in the target energy budget. -/
private theorem choose_power {e E c M B t : ℝ} (he : 0 < e) (heE : e ≤ E)
    (hc : 0 < c) (hM : 1 ≤ M) (hB : 0 < B) (ht : 0 < t)
    (heq : t^2 * E * M = c^2 * e) (n : ℕ) :
    ∃ k : ℕ, 2 * B * n ≤ k * t^2 ∧
      ((k:ℝ) + 1) * e ≤ (2 * B / c^2 * n + 2) * M * E := by
  let z := 2 * B * n / t^2
  have hz : 0 ≤ z := by unfold z; positivity
  refine ⟨⌈z⌉₊, (div_le_iff₀ (sq_pos_of_pos ht)).mp (Nat.le_ceil z), ?_⟩
  have hstep : z * e = 2 * B / c^2 * n * M * E := by
    unfold z
    field_simp
    linarith only [congrArg (fun x : ℝ => (n:ℝ)*x) heq]
  have hle : e ≤ M * E := heE.trans (le_mul_of_one_le_left (he.le.trans heE) hM)
  linarith only [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hz).le he.le, hstep, hle]

theorem improve_of_dilation [Infinite G] (hS : Marks S) (hdil : Dilation S) : Improve S := by
  obtain ⟨l,c,δ,hl,hc,hc1,hδ,hd⟩ := hdil
  let L := (l:ℝ)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast (by omega : 1 ≤ l)
  have hLp : 0 < L := one_pos.trans_le hL
  let B := 2 * L^2
  have hB : 0 < B := by unfold B; positivity
  let C := 2 * B / c^2
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨n, hn⟩ := large_scales C
  let M := (L^n)^2
  have hM : 1 ≤ M := one_le_pow₀ (one_le_pow₀ hL)
  have hMp : 0 < M := one_pos.trans_le hM
  let D := 6 * (C*n + 2) * M
  let K := 2 * D
  have hD : 1 < D := by
    unfold D
    have ht : 1 < 6 * (C * n + 2) := by
      linarith only [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) n)]
    exact ht.trans_le (le_mul_of_one_le_right (one_pos.trans ht).le hM)
  have hDp : 0 < D := one_pos.trans hD
  have hK : 0 < K := by unfold K; positivity
  have hg : 18*K ≤ B^n := by
    have heq : B^n = 2^n * M := by unfold M B; rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [heq]
    unfold K D
    linarith only [mul_le_mul_of_nonneg_right hn hMp.le]
  refine ⟨D, K, δ*c^2/M/2, hD, by unfold K; linarith, by positivity, ?_⟩
  intro f hf hne hfE
  let E := 2 * (energy S f / ‖f‖^2)
  obtain ⟨v,hv,hv1,hv2,he,heE,hdef⟩ := smooth hS hf hne
  have hnf := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hE : E ≤ δ*c^2/M := by
    have h := (div_le_iff₀ hnf).mpr hfE
    unfold E
    linarith only [h]
  obtain ⟨t,ht,hte,hcard⟩ := dball_scales hL hc hc1 hδ hd n hv hv1 he heE hE hdef
  obtain ⟨k,hk,hke⟩ := choose_power he heE hc hM hB ht hte n
  have hvol := one_le_volume hf hne
  have hvolp : 0 < volume f := one_pos.trans_le hvol
  have hEp : 0 < E := he.trans_le heE
  have hae : ((k:ℝ) + 1) * energy S v ≤ (D * (energy S f / ‖f‖^2)) / 3 := by
    change _ ≤ (C*n + 2) * M * E at hke
    unfold D
    unfold E at hke
    linarith only [hke]
  have hsum : ∑ x ∈ diffs v, corr v x ^ (k+1) ≤ volume f / K / 3 := by
    have hz := high_power_sum hv hv1 ht hB hk hcard
    apply le_of_mul_le_mul_left _ (pow_pos hB n)
    apply hz.trans
    rw [div_div, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < K*3)]
    have hx := mul_le_mul_of_nonneg_right hv2 hK.le
    have hy := mul_le_mul_of_nonneg_right hg hvolp.le
    linarith only [hx, hy]
  have hfp := div_pos (energy_pos hS hne) hnf
  obtain ⟨g,hg',hne',hge,hgt⟩ :=
    tensor_cut hv hv1 k (mul_pos hDp hfp) (div_pos hvolp hK) hae hsum
  refine ⟨g, hg', hne', ?_, ?_⟩
  · rw [← mul_div_assoc, div_mul_eq_mul_div] at hge
    exact (le_div_iff₀ hnf).mp hge
  · have hgn := sq_pos_of_pos (norm_pos_iff.mpr hne')
    rw [volume, ← mul_div_assoc, div_le_iff₀ hgn]
    rw [div_mul_eq_mul_div, le_div_iff₀ hK] at hgt
    linarith only [hgt]
end Occupation10
