import RankTest.Probability

/-! A finite ordinary alphabet. The two biased Bernoulli weights differ by a factor of four.
An independent tag labels a bit, and an independent field element supplies the shear. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Bank
open Classical

abbrev Tag (N : ℕ) := Fin (2^N)
abbrev Base (N : ℕ) := Bool × Bool × Tag N
abbrev Letter (N : ℕ) (k : Type) := Base N × k

variable {N : ℕ} {k : Type} [Fintype k] [Nonempty k]

def biased (b s : Bool) : ℝ := (if s = b then 4 else 1) / 10

def weight (b : Bool) (a : Letter N k) : ℝ :=
  biased b a.1.2.1 * ((2 : ℝ)^N)⁻¹ * (Fintype.card k : ℝ)⁻¹

theorem weight_pos (b : Bool) (a : Letter N k) : 0 < weight b a := by
  unfold weight biased
  split <;> positivity

omit [Nonempty k] in
theorem weight_rat (b : Bool) (a : Letter N k) :
    ∃ q : ℚ, (q : ℝ) = weight b a := by
  refine ⟨(if a.1.2.1 = b then 4 else 1) / 10 * ((2 : ℚ)^N)⁻¹ *
    (Fintype.card k : ℚ)⁻¹, ?_⟩
  simp [weight, biased, apply_ite Rat.cast]

theorem weight_compare (b c : Bool) (a : Letter N k) : weight b a ≤ 4 * weight c a := by
  unfold weight
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold biased
  split_ifs <;> norm_num

theorem sum_scalar (b : Bool) (f : Base N → ℝ) :
    (∑ a : Letter N k, weight b a * f a.1) =
      ∑ x : Base N, biased b x.2.1 * ((2 : ℝ)^N)⁻¹ * f x := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hk : (Fintype.card k : ℝ) ≠ 0 := by positivity
  field_simp

theorem sum_tag (b : Bool) (f : Bool → Bool → ℝ) :
    (∑ a : Letter N k, weight b a * f a.1.1 a.1.2.1) =
      ∑ t : Bool, ∑ s : Bool, biased b s * f t s := by
  rw [sum_scalar (k := k) b (fun x : Base N => f x.1 x.2.1), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem weight_norm (N : ℕ) (k : Type) [Fintype k] [Nonempty k] (b : Bool) :
    ∑ a : Letter N k, weight b a = 1 := by
  have h := sum_tag (N := N) (k := k) b (fun _ _ => 1)
  simp only [mul_one] at h
  rw [h]
  cases b <;> norm_num [Fintype.sum_bool, biased]

def law (N : ℕ) (k : Type) [Fintype k] [Nonempty k] (b : Bool) : Law (Letter N k) where
  val := weight b
  nonneg a := (weight_pos b a).le
  norm := weight_norm N k b


def tick (a : Letter N k) : Bool := a.1.1
def tag (a : Letter N k) : Tag N := a.1.2.2
def sign (s : Bool) : ℤ := if s then 1 else -1
def step (a : Letter N k) : ℤ := if tick a then 0 else sign a.1.2.1
def tilt (b : Bool) (x : ℤ) : ℤ := if b then -x else x

theorem tick_avg (N : ℕ) (k : Type) [Fintype k] [Nonempty k] (b : Bool) :
    (∑ a, (law N k b).val a * bit (tick a = true)) = 1 / 2 := by
  change (∑ a : Letter N k, weight b a * bit (a.1.1 = true)) = _
  rw [sum_tag (N := N) (k := k) b (fun t _ => bit (t = true))]
  cases b <;> norm_num [Fintype.sum_bool, biased, bit]

theorem mgf (N : ℕ) (k : Type) [Fintype k] [Nonempty k] (b : Bool) :
    (∑ a, (law N k b).val a * (2 : ℝ) ^ tilt b (step a)) = 9 / 10 := by
  change (∑ a : Letter N k, weight b a * (2 : ℝ) ^
    tilt b (if a.1.1 then 0 else sign a.1.2.1)) = _
  rw [sum_tag (N := N) (k := k) b (fun t s =>
    (2 : ℝ) ^ tilt b (if t then 0 else sign s))]
  cases b <;> norm_num [Fintype.sum_bool, biased, tilt, sign]


theorem avg_tag (k : Type) [Fintype k] [Nonempty k] (b : Bool) (s : Finset (Tag N)) :
    (∑ a, (law N k b).val a * bit (tag a ∈ s)) =
    (s.card : ℝ) * ((2 : ℝ)^N)⁻¹ := by
  change (∑ a : Letter N k, weight b a * bit (a.1.2.2 ∈ s)) = _
  rw [sum_scalar (k := k) b (fun x : Base N => bit (x.2.2 ∈ s)), Fintype.sum_prod_type]
  have hs : ∑ i : Tag N, bit (i ∈ s) = (s.card : ℝ) := by
    have he : (Finset.univ.filter fun i => i ∈ s) = s := by ext; simp
    have ht : ∑ i : Tag N, (if i ∈ s then (1 : ℝ) else 0) = (s.card : ℝ) := by
      rw [Finset.sum_boole, he]
    refine Eq.trans ?_ ht
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [bit, hi]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hs, Fintype.sum_bool]
  cases b <;> norm_num [biased] <;> ring

/-- Conditional on the two coins and the tag, at most one scalar is forbidden. -/
theorem one_exception (b : Bool) {q : Letter N k → Prop}
    (h : ∀ x : Base N, ∀ c d, q (x,c) → q (x,d) → c = d) :
    (∑ a, (law N k b).val a * bit (q a)) ≤ (Fintype.card k : ℝ)⁻¹ := by
  have htotal := (law N k b).norm
  calc
    _ ≤ ∑ a, (law N k b).val a * (Fintype.card k : ℝ)⁻¹ := by
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro x _
      have hh : ∑ c : k, bit (q (x,c)) ≤ 1 := by
        have hcard : (Finset.univ.filter fun c => q (x,c)).card ≤ 1 := by
          exact Finset.card_le_one.mpr fun c hc d hd =>
            h x c d (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2
        simp only [bit, Finset.sum_boole]
        exact_mod_cast hcard
      change (∑ c : k, weight b (x,c) * bit (q (x,c))) ≤
        ∑ c : k, weight b (x,c) * (Fintype.card k : ℝ)⁻¹
      simp only [weight, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (weight_pos b (x, Classical.arbitrary k)).le
      rwa [mul_inv_cancel₀ (by positivity : (Fintype.card k : ℝ) ≠ 0)]
    _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]

end LiouvilleProblem.Bank
