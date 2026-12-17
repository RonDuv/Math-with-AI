import Return08.Walk

/-! Extract the return bound from a bound on finite double sums of the Green series. -/

set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Return08
open Finset
variable {G : Type} [Group G] {S : Finset G}

private def normalized (S : Finset G) (n : ℕ) : ℝ :=
  returnProb S n / spectralRadius S ^ n

private lemma normalized_nonneg (hm : Marking S) (n : ℕ) :
    0 ≤ normalized S n :=
  div_nonneg (prob_interval hm n 1).1 (pow_nonneg (radius_pos hm).le n)

/-- Sum the squares of differences of two normalized walk kernels. -/
private lemma normalized_midpoint (hm : Marking S) (i j : ℕ) :
    2 * normalized S (i+j) ≤ normalized S (i+i) + normalized S (j+j) := by
  have dot (a b : ℕ) := (walk_dot hm a b 1).div_const (spectralRadius S ^ (a+b))
  refine hasSum_le ?_ ((dot i j).mul_left 2) ((dot i i).add (dot j j))
  intro x
  simp only [pow_add, mul_div_mul_comm]
  simpa only [sq, mul_assoc] using two_mul_le_add_sq
    (walk S i 1 x / spectralRadius S ^ i) (walk S j 1 x / spectralRadius S ^ j)

/-- A positive first difference in a convex sequence would force linear growth. -/
private lemma bounded_convex_antitone (f : ℕ → ℝ) (hb : ∀ i, f i ≤ 1)
    (hc : ∀ i, 2 * f (i+1) ≤ f i + f (i+2)) : Antitone f := by
  have hmono : Monotone (fun i => f (i+1) - f i) := by
    apply monotone_nat_of_le_succ
    intro i
    linarith only [hc i]
  apply antitone_nat_of_succ_le
  intro i
  apply le_of_not_gt
  intro hi
  have growth (m : ℕ) : f i + m * (f (i+1) - f i) ≤ f (i+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : f (i+1) - f i ≤ f (i+m+1) - f (i+m) :=
        hmono (Nat.le_add_right i m)
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [ih, hstep]
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 - f i) / (f (i+1) - f i))
  have hgt := (div_lt_iff₀ (sub_pos.mpr hi)).mp hm
  linarith only [hgt, growth m, hb (i+m)]

private lemma even_antitone (hm : Marking S) :
    Antitone (fun i : ℕ => normalized S (i+i)) := by
  apply bounded_convex_antitone
  · intro i
    exact (div_le_one (pow_pos (radius_pos hm) _)).mpr ((radius_rate hm).2 _)
  · intro i
    have h := normalized_midpoint hm i (i+2)
    rw [show i + (i+2) = (i+1)+(i+1) by omega] at h
    exact h

/-- Splitting n into its two nearest halves also covers odd times. -/
private lemma normalized_le_even (hm : Marking S) {i n : ℕ} (hi : i+i ≤ n) :
    normalized S n ≤ normalized S (i+i) := by
  have h := normalized_midpoint hm (n/2) (n-n/2)
  rw [show n/2 + (n-n/2) = n by omega] at h
  have h₁ : normalized S (n/2+n/2) ≤ normalized S (i+i) :=
    even_antitone hm (show i ≤ n/2 by omega)
  have h₂ : normalized S (n-n/2+(n-n/2)) ≤ normalized S (i+i) :=
    even_antitone hm (show i ≤ n-n/2 by omega)
  linarith only [h, h₁, h₂]

/-- A uniform discount for every time up to n, by Bernoulli's inequality. -/
private lemma discount_lower {r L : ℝ} {n : ℕ} (hr : 0 < r) (hL : r < L)
    (hshift : (n : ℝ) * (L - r) ≤ L / 2) :
    1 / 2 ≤ (r / L) ^ n := by
  have hLp := hr.trans hL
  have hratio := div_pos hr hLp
  have hpow := one_add_mul_le_pow (a := r/L - 1) (by linarith only [hratio]) n
  rw [show 1 + (r/L - 1) = r/L by ring] at hpow
  apply le_trans _ hpow
  field_simp
  linarith only [hshift]

private def evenTimes (n : ℕ) : Finset ℕ :=
  (range (n/4 + 1)).image (fun i => 2*i)

private lemma evenTimes_card (n : ℕ) : (n : ℝ) ^ 2 / 16 ≤ ((evenTimes n).card : ℝ)^2 := by
  have h : n ≤ 4 * (evenTimes n).card := by
    unfold evenTimes
    rw [card_image_of_injective _ (fun i j hij => by omega), card_range]
    omega
  have h' : (n : ℝ) ≤ 4 * ((evenTimes n).card : ℝ) := by exact_mod_cast h
  have hh := (sq_le_sq₀ (Nat.cast_nonneg n) (by positivity)).mpr h'
  linarith only [hh]

private lemma pair_lower (hm : Marking S) {n i j : ℕ} {L : ℝ}
    (hL : spectralRadius S < L) (hL₁ : L ≤ 1)
    (hd : 1 / 2 ≤ (spectralRadius S / L) ^ n)
    (hi : i ∈ evenTimes n) (hj : j ∈ evenTimes n) :
    normalized S n / 2 ≤ returnProb S (i+j) / L ^ (i+j+2) := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  rw [mem_range] at ha hb
  rw [show 2*a + 2*b = (a+b)+(a+b) by omega]
  let k := a+b
  have hk : k+k ≤ n := by dsimp [k]; omega
  have hr := radius_pos hm
  have hLp := hr.trans hL
  have hratio := hd.trans (pow_le_pow_of_le_one (div_pos hr hLp).le
    ((div_le_one hLp).mpr hL.le) hk)
  calc
    _ = normalized S n * (1/2) := by ring
    _ ≤ normalized S (k+k) * (spectralRadius S / L) ^ (k+k) :=
      mul_le_mul (normalized_le_even hm hk) hratio (by norm_num) (normalized_nonneg hm _)
    _ = returnProb S (k+k) / L ^ (k+k) := by
      rw [normalized, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ hr.ne')]
    _ ≤ returnProb S (k+k) / L ^ (k+k+2) :=
      div_le_div_of_nonneg_left (prob_interval hm _ 1).1 (pow_pos hLp _)
        (pow_le_pow_of_le_one hLp.le hL₁ (Nat.le_add_right _ _))

private lemma block_lower (hm : Marking S) {n : ℕ} {L : ℝ}
    (hL : spectralRadius S < L) (hL₁ : L ≤ 1)
    (hd : 1 / 2 ≤ (spectralRadius S / L) ^ n) :
    (n : ℝ)^2 * normalized S n / 32 ≤
      ∑ i ∈ evenTimes n, ∑ j ∈ evenTimes n, returnProb S (i+j) / L ^ (i+j+2) := by
  calc
    _ = ((n : ℝ)^2 / 16) * (normalized S n / 2) := by ring
    _ ≤ ((evenTimes n).card : ℝ)^2 * (normalized S n / 2) :=
      mul_le_mul_of_nonneg_right (evenTimes_card n)
        (div_nonneg (normalized_nonneg hm n) (by norm_num))
    _ = ∑ _i ∈ evenTimes n, ∑ _j ∈ evenTimes n, normalized S n / 2 := by
      simp only [sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ _ := sum_le_sum fun _ hi => sum_le_sum fun _ hj => pair_lower hm hL hL₁ hd hi hj

/-- A uniform upper bound on the discounted double sums implies the exact
return estimate at all positive integer times. -/
theorem squared_estimate (hm : Marking S) (hr : spectralRadius S < 1)
    (C : ℝ)
    (h : ∀ L : ℝ, spectralRadius S < L → L ≤ (1 + spectralRadius S) / 2 →
      ∀ t : Finset ℕ, (L - spectralRadius S) *
        (∑ n ∈ t, ∑ m ∈ t, returnProb S (n+m) / L ^ (n+m+2)) ^ 2 ≤ C) :
    ∀ n : ℕ, 1 ≤ n → (n : ℝ)^3 * (returnProb S n)^2 ≤
      (1024 * C / (spectralRadius S * (1 - spectralRadius S) / 2)) *
        (spectralRadius S ^ n)^2 := by
  have hrp := radius_pos hm
  let α := spectralRadius S * (1 - spectralRadius S) / 2
  have hα : 0 < α := div_pos (mul_pos hrp (sub_pos.mpr hr)) (by norm_num)
  intro n hn
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let L := spectralRadius S + α / (n : ℝ)
  have hL : spectralRadius S < L := lt_add_of_pos_right _ (div_pos hα hnp)
  have hLmax : L ≤ (1 + spectralRadius S) / 2 := by
    have hsmall : α / (n : ℝ) ≤ α :=
      (div_le_iff₀ hnp).mpr (le_mul_of_one_le_right hα.le hn₁)
    have hcap : α ≤ (1 - spectralRadius S) / 2 := by
      unfold α
      nlinarith only [sq_nonneg (1 - spectralRadius S)]
    unfold L
    linarith only [hsmall, hcap]
  have hshift : (n : ℝ) * (L - spectralRadius S) ≤ L / 2 := by
    rw [show L - spectralRadius S = α / (n : ℝ) by unfold L; ring,
      mul_div_cancel₀ _ hnp.ne']
    have hhalf : α ≤ spectralRadius S / 2 := by
      unfold α
      linarith only [sq_nonneg (spectralRadius S)]
    linarith only [hhalf, hL]
  have hd := discount_lower hrp hL hshift
  have hblock := block_lower hm hL (by linarith only [hLmax, hr]) hd
  have hnorm := normalized_nonneg hm n
  have hsq := (sq_le_sq₀ (by positivity) ((show 0 ≤ (n : ℝ)^2 * normalized S n / 32
    by positivity).trans hblock)).mpr hblock
  have hmain := (mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hL.le)).trans
    (h L hL hLmax (evenTimes n))
  rw [show L - spectralRadius S = α / (n : ℝ) by unfold L; ring] at hmain
  calc
    _ = (α / (n : ℝ) * ((n : ℝ)^2 * normalized S n / 32)^2) *
        (1024 / α * (spectralRadius S ^ n)^2) := by
      unfold normalized
      field_simp
      ring
    _ ≤ C * (1024 / α * (spectralRadius S ^ n)^2) :=
      mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = _ := by ring

/-- Package the estimate with one positive constant for the whole walk. -/
theorem return_from_green (hm : Marking S) (hr : spectralRadius S < 1)
    (C : ℝ) (hC : 0 < C)
    (h : ∀ L : ℝ, spectralRadius S < L → L ≤ (1 + spectralRadius S) / 2 →
      ∀ t : Finset ℕ, (L - spectralRadius S) *
        (∑ n ∈ t, ∑ m ∈ t, returnProb S (n+m) / L ^ (n+m+2)) ^ 2 ≤ C) :
    ReturnBound S := by
  have hp := radius_pos hm
  have hg := sub_pos.mpr hr
  exact ⟨1024 * C / (spectralRadius S * (1 - spectralRadius S) / 2),
    by positivity, squared_estimate hm hr C h⟩

end Return08
end
