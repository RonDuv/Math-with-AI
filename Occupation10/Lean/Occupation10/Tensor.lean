import Occupation10.Correlation

/-! A product of correlations is a finite sum of correlations. The diagonal
right action preserves the quotient of two coordinates in the order y x⁻¹. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace Pointwise
noncomputable section
namespace Occupation10
variable {G : Type} [Group G]

def slice (u v : G →₀ ℝ) (g : G) : G →₀ ℝ :=
  Finsupp.onFinset u.support (fun x => u x * v (g*x))
    (fun _ hx => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hx))

@[simp] theorem slice_apply (u v : G →₀ ℝ) (g x : G) :
    slice u v g x = u x * v (g*x) := rfl

theorem slice_support (u v : G →₀ ℝ) (g : G) :
    (slice u v g).support ⊆ u.support := by
  intro i hi
  rw [Finsupp.mem_support_iff, slice_apply] at hi
  exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hi)

theorem corr_slice (u v : G →₀ ℝ) (g x : G) :
    corr (slice u v g) x = ∑ i ∈ u.support, u i * u (i*x) * (v (g*i) * v (g*i*x)) := by
  rw [corr_eq, Finset.sum_subset (slice_support u v g)
    (fun i _ hi => by rw [not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi), zero_mul])]
  apply Finset.sum_congr rfl
  intro i _
  simp only [slice_apply, mul_assoc]
  ring

theorem corr_product (u v : G →₀ ℝ) (x : G) :
    corr u x * corr v x =
      ∑ g ∈ v.support * u.support⁻¹, corr (slice u v g) x := by
  simp only [corr_slice]
  rw [Finset.sum_comm, corr_eq, corr_eq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  apply Finset.sum_of_injOn (· * i⁻¹) (mul_left_injective _).injOn
  · exact fun _ hj => Finset.mul_mem_mul hj (Finset.inv_mem_inv hi)
  · intro g _ hg
    have : v (g*i) = 0 := by
      by_contra h
      exact hg ⟨g*i, Finsupp.mem_support_iff.mpr h, mul_inv_cancel_right _ _⟩
    rw [this, zero_mul, mul_zero]
  · intro j _
    rw [inv_mul_cancel_right]

/-- A linear inequality on finite correlation kernels can also be used on powers. -/
theorem corr_lift {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x)
    (A : (G → ℝ) → Prop)
    (hsum : ∀ (T : Finset G) (p : G → G → ℝ), (∀ g ∈ T, A (p g)) →
      A (fun x => ∑ g ∈ T, p g x))
    (hbase : ∀ u : G →₀ ℝ, (∀ x, 0 ≤ u x) → u.support ⊆ f.support → A (corr u))
    (n : ℕ) (u : G →₀ ℝ) (hu : ∀ x, 0 ≤ u x) (hs : u.support ⊆ f.support) :
    A (fun x => corr u x * (corr f x)^n) := by
  induction n generalizing u with
  | zero => simpa only [pow_zero, mul_one] using hbase u hu hs
  | succ n ih =>
    have h := hsum (f.support * u.support⁻¹)
      (fun g x => corr (slice u f g) x * corr f x ^ n)
      (fun g _ => ih _ (fun x => mul_nonneg (hu x) (hf (g*x)))
        ((slice_support u f g).trans hs))
    simpa only [← Finset.sum_mul, ← corr_product, pow_succ', mul_assoc] using h

/-- If the desired cut does not exist, this linear inequality holds on every slice. -/
def rayIneq (S T : Finset G) (a b : ℝ) (p : G → ℝ) : Prop :=
  a*b*p 1 ≤ b * avg S (fun s => 2 * (p 1 - p s)) + a * ∑ x ∈ T, p x

theorem rayIneq_sum (S T : Finset G) (a b : ℝ) (U : Finset G) (p : G → G → ℝ)
    (h : ∀ g ∈ U, rayIneq S T a b (p g)) :
    rayIneq S T a b (fun x => ∑ g ∈ U, p g x) := by
  unfold rayIneq at *
  have h' := Finset.sum_le_sum h
  rw [Finset.mul_sum, Finset.sum_comm (s := T)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← avg_sum U S (fun g s => 2 * (p g 1 - p g s))] at h'
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using h'

theorem rayIneq_base {S : Finset G} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {v : G →₀ ℝ}
    (hbad : ∀ u : G →₀ ℝ, (∀ x, 0 ≤ u x) → u ≠ 0 →
      energy S u ≤ a * ‖u‖^2 → b * ‖u‖^2 < (total u)^2)
    (u : G →₀ ℝ) (hu : ∀ x, 0 ≤ u x) (hs : u.support ⊆ v.support) :
    rayIneq S (diffs v) a b (corr u) := by
  have hsub : diffs u ⊆ diffs v := by
    intro g hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨z,hz,rfl⟩ := Finset.mem_inv.mp hx
    exact mem_diffs (hs hz) (hs hy)
  unfold rayIneq
  rw [corr_one, sum_corr hsub]
  have he : avg S (fun s => 2 * (‖u‖ ^ 2 - corr u s)) = energy S u := by
    simp only [energy, corr_disp]
  rw [he]
  by_cases hzero : u = 0
  · subst u
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, total_zero, add_zero]
    exact mul_nonneg hb (energy_nonneg _ _)
  by_cases h : energy S u ≤ a * ‖u‖^2
  · have ht := mul_le_mul_of_nonneg_left (hbad u hu hzero h).le ha
    linarith only [ht, mul_nonneg hb (energy_nonneg S u)]
  · have ht := mul_le_mul_of_nonneg_left (le_of_not_ge h) hb
    linarith only [ht, mul_nonneg ha (sq_nonneg (total u))]

theorem pow_avg_bound (S : Finset G) {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x)
    (hf1 : ‖f‖ = 1) (n : ℕ) :
    avg S (fun s => 2 * (1 - (corr f s)^n)) ≤ (n : ℝ) * energy S f := by
  rw [energy, ← avg_mul]
  apply avg_mono
  intro x _
  rw [corr_disp, hf1, one_pow]
  have hz := corr_nonneg hf x
  have h1 := corr_le f x
  rw [hf1, one_pow] at h1
  have h : 1 - corr f x ^ n ≤ (n : ℝ) * (1 - corr f x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hpow := pow_le_one₀ hz h1 (n := n)
      linarith only [ih, mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr h1)]
  linarith only [h]

theorem tensor_cut {S : Finset G} {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) (hf1 : ‖f‖ = 1)
    (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : ((n : ℝ) + 1) * energy S f ≤ a / 3)
    (hv : ∑ x ∈ diffs f, (corr f x)^(n+1) ≤ b / 3) :
    ∃ u : G →₀ ℝ, (∀ x, 0 ≤ u x) ∧ u ≠ 0 ∧
      energy S u ≤ a * ‖u‖^2 ∧ (total u)^2 ≤ b * ‖u‖^2 := by
  by_contra! hbad
  have h := corr_lift hf (rayIneq S (diffs f) a b) (rayIneq_sum _ _ _ _)
    (rayIneq_base ha.le hb.le hbad) n f hf (Finset.Subset.refl _)
  unfold rayIneq at h
  simp only [corr_one, hf1, one_pow, mul_one, ← pow_succ'] at h
  have ha' := mul_le_mul_of_nonneg_left hv ha.le
  have he' := pow_avg_bound S hf hf1 (n+1)
  rw [Nat.cast_succ] at he'
  have hb' := mul_le_mul_of_nonneg_left (he'.trans he) hb.le
  linarith only [h, ha', hb', mul_pos ha hb]
end Occupation10
