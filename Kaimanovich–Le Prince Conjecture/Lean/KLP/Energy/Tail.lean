import KLP.Products.Moment
import KLP.Products.Peak
import KLP.Energy.Group
import KLP.Energy.Local

/-! Products near the chamber walls are exponentially negligible. -/
open KLP.Haar KLP.Exterior KLP.Renewal
set_option autoImplicit false
noncomputable section
namespace KLP.Shell.Walk

variable {Γ : Subgroup (G 7)} {R L C : ℝ} {w : Walk Γ R L}

theorem deviation_large (hR : 0 ≤ R) {g : G 7} {n : ℕ}
    (hg : ¬Regular (kappa g) (R*n/2)) (k : K) :
    R*n/8 < deviation (R*n) g k := by
  by_contra! h
  have h' : ‖kappa g - center (R*n)‖ ≤ R*n/8 := (le_max_left _ _).trans h
  apply hg
  intro i j hij
  linarith [(regular_center (mul_nonneg hR (Nat.cast_nonneg n))).near (kappa g) i j hij]

theorem irregular_tail (hb : Bounds w C) (hl : L ≤ R/16)
    {n : ℕ} {S : Finset (G 7)} (hS : S ⊆ w.products n)
    (h : ∀ g ∈ S, ¬Regular (kappa g) (R*n/2)) :
    ∑ g ∈ S, w.square n g ≤ (C^n)^2 * Real.exp (-(R*n)/128) := by
  have hc := hb.pos
  have ht := mul_le_mul_of_nonneg_right (excess_moment hb n 1)
    (show 0 ≤ C^n * Real.exp (-(R*n)/128) by positivity)
  refine le_trans ?_ (ht.trans_eq (by ring))
  rw [avg, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hS (fun g _ _ =>
    mul_nonneg (mul_nonneg (w.coeff_nonneg _ _)
      (show 0 ≤ excess R L n 1 g from (Real.exp_pos _).le)) (by positivity)))
  refine Finset.sum_le_sum fun g hg => ?_
  have he : 1 ≤ excess R L n 1 g * Real.exp (-(R*n)/128) := by
    rw [excess, ← Real.exp_add, Real.one_le_exp_iff]
    linarith [deviation_large w.R_pos.le (h g hg) 1, mul_le_mul_of_nonneg_right hl
      (Nat.cast_nonneg (α := ℝ) n)]
  rw [square, smul_eq_mul, sq, mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((peak hb n g (hS hg)).trans
    (le_mul_of_one_le_right (by positivity) he)) (w.coeff_nonneg _ _)).trans_eq ?_
  ring


theorem irregular_small (hb : Bounds w C) (hl : L ≤ R/16)
    (hR : L^6 * (4*C)^2 ≤ Real.exp (R/256))
    {n : ℕ} (hn : 0 < n) {S : Finset (G 7)} (hS : S ⊆ w.products n)
    (h : ∀ g ∈ S, ¬Regular (kappa g) (R*n/2)) :
    ∑ g ∈ S, w.square n g ≤ (L^6)⁻¹ * (decay n)^2 * Real.exp (-(R*n)/256) := by
  have hc := hb.pos
  have hh := w.L_pos
  have hd := decay_iter 0 n
  rw [decay_zero, zero_add] at hd
  have hs : L^6 * (4^n*C^n)^2 ≤ Real.exp (R*n/256) := by
    have he := pow_le_pow_left₀ (by positivity) hR n
    rw [mul_pow, ← pow_mul (4*C), Nat.mul_comm 2 n, pow_mul, mul_pow (4:ℝ),
      ← Real.exp_nat_mul] at he
    refine le_trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (one_le_pow₀ w.large (n := 6)) hn.ne') (sq_nonneg _)) (he.trans_eq ?_)
    congr 1
    ring
  refine (irregular_tail hb hl hS h).trans ?_
  rw [mul_assoc, le_inv_mul_iff₀ (by positivity)]
  have hp := mul_le_mul_of_nonneg_right hs (show 0 ≤ decay n ^ 2 * Real.exp (-(R*n)/128)
    by positivity)
  refine le_trans (le_trans ?_ hp) ?_
  · convert le_mul_of_one_le_right (show 0 ≤ L^6 * ((C^n)^2 * Real.exp (-(R*n)/128))
      by positivity) (one_le_pow₀ hd (n := 2)) using 1
    ring
  · rw [mul_left_comm, ← Real.exp_add]
    exact le_of_eq (by ring_nf)

end KLP.Shell.Walk
