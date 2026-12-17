import Tensor.GateCosts

/-! Arithmetic needed for a conditional rank gain. -/
open scoped BigOperators TensorProduct
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Tensor

theorem retained_arithmetic {a w r c u δ d i f D : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hu : u*w ≤ r)
    (hd : d ≤ δ) (hi : i ≤ δ) (hf : f ≤ δ*a) (hD : D*(1+2*w) ≤ δ)
    (h : a*r ≤ c + d*(a*w) + i*(a*w) + f*w + D*(a*(w*(1+2*w)))) :
    a * (u-4*δ) * w ≤ c := by
  have h₁ := mul_le_mul_of_nonneg_left hu ha
  have h₂ := mul_le_mul_of_nonneg_right hd (mul_nonneg ha hw)
  have h₃ := mul_le_mul_of_nonneg_right hi (mul_nonneg ha hw)
  have h₄ := mul_le_mul_of_nonneg_right hf hw
  have h₅ := mul_le_mul_of_nonneg_right hD (mul_nonneg ha hw)
  linarith

theorem failures_le (t : Test) (k n : ℕ) (hl : n ≤ t.L) {δ : ℝ} (hδ : 0 < δ)
    (hk : 1 ≤ k*t.p*δ) :
    avg t.Q n (fun x => failures (path t.g t.v x) k (n+1)) ≤ δ*((n:ℝ)+1) := by
  let m := avg t.Q n (fun x => failures (path t.g t.v x) k (n+1))
  have he : 0 ≤ m := by
    unfold m avg
    exact Finset.sum_nonneg fun x _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => (t.posQ _).le)
      (Finset.sum_nonneg fun j _ => flag_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_right hk he
  have h₂ : k * (m*t.p) ≤ (n:ℝ)+1 := expected_failures t k n hl
  have h₃ := mul_le_mul_of_nonneg_left h₂ hδ.le
  change m ≤ _
  linarith

theorem counts_le (n L : ℕ) (hn : n ≤ L) (m : ℕ) (hm : 0 < m)
    {δ : ℝ} (h : (L:ℝ)^2 ≤ δ*m) : (n:ℝ)^2/m ≤ δ :=
  (div_le_iff₀ (by positivity)).mpr
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) _).trans h)

theorem square_loss {b s δ : ℝ} {D : ℕ} (hD : 0 < D) (hb : 0 < b) (hs : 0 < s)
    (hd : 1+2*(1/b) ≤ δ*D) : 1/(D:ℝ)*(1+2*(1/(s+b))) ≤ δ := by
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  have h : 1/(s+b) ≤ 1/b := div_le_div_of_nonneg_left zero_le_one hb (le_add_of_nonneg_left hs.le)
  linarith

end LiouvilleProblem.Tensor
