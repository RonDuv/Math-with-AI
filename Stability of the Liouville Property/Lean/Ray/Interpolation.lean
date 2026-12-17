import Ray.Physical

/-! Exact linear interpolation on a finite interval and on a half-line. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray

def affine (a b : ℝ) (L d : ℕ) := a + d / (L:ℝ) * (b-a)

@[simp] theorem affine_zero (a b : ℝ) (L : ℕ) : affine a b L 0 = a := by simp [affine]

theorem affine_end (a b : ℝ) {L : ℕ} (hL : 0 < L) : affine a b L L = b := by
  have h : (L:ℝ) ≠ 0 := by positivity
  rw [affine, div_self h]
  ring

theorem affine_mid (a b : ℝ) (L d : ℕ) :
    affine a b L (d+2) + affine a b L d = 2 * affine a b L (d+1) := by
  unfold affine
  push_cast
  ring

theorem affine_bounds {a b c : ℝ} (ha : 0 ≤ a ∧ a ≤ c) (hb : 0 ≤ b ∧ b ≤ c)
    {d L : ℕ} (hd : d ≤ L) : 0 ≤ affine a b L d ∧ affine a b L d ≤ c := by
  by_cases hl : L = 0
  · simpa [affine, hl] using ha
  let p := (d:ℝ)/L
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ 1-p :=
    sub_nonneg.mpr ((div_le_one (by positivity : 0 < (L:ℝ))).mpr (by exact_mod_cast hd))
  rw [show affine a b L d = (1-p)*a + p*b by unfold p affine; ring]
  constructor
  · exact add_nonneg (mul_nonneg hq ha.1) (mul_nonneg hp hb.1)
  · linarith [mul_le_mul_of_nonneg_left ha.2 hq, mul_le_mul_of_nonneg_left hb.2 hp]


/-- Constancy of the first difference, including the endpoints. -/
theorem interval_linear (u : ℕ → ℝ) (L : ℕ)
    (h : ∀ d, d+2 ≤ L → u (d+2) + u d = 2*u (d+1)) {k : ℕ} (hk : k ≤ L) :
    u k = u 0 + k * (u 1 - u 0) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h0 h1 =>
    push_cast
    have hh := h k hk
    specialize h1 (by omega)
    specialize h0 (by omega)
    push_cast at h1
    linarith

theorem interpolate (u : ℕ → ℝ) {L : ℕ} (hL : 0 < L)
    (h : ∀ d, d+2 ≤ L → u (d+2) + u d = 2*u (d+1)) {k : ℕ} (hk : k ≤ L) :
    u k = affine (u 0) (u L) L k := by
  have hl := interval_linear u L h (le_refl L)
  have hp : (L : ℝ) ≠ 0 := by positivity
  conv_lhs => rw [interval_linear u L h hk]
  rw [affine, hl]
  field_simp
  ring

/-- Bounded above convex sequences on a ray are nonincreasing. -/
theorem halfline_max (u : ℕ → ℝ) (B : ℝ) (hb : ∀ n, u n ≤ B)
    (h : ∀ n, 2*u (n+1) ≤ u (n+2)+u n) : Antitone u := by
  apply antitone_nat_of_succ_le
  intro i
  by_contra! hi
  let d := u (i+1) - u i
  have hd : 0 < d := sub_pos.mpr hi
  have hdiff (n : ℕ) : d ≤ u (i+n+1) - u (i+n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [← Nat.add_assoc, Nat.add_assoc i n 1, ← Nat.add_assoc i n 1]
      linarith [h (i+n)]
  have hsum (n : ℕ) : u i + n*d ≤ u (i+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith [hdiff n]
  obtain ⟨n, hn⟩ := exists_nat_gt ((B-u i) / d)
  rw [div_lt_iff₀ hd] at hn
  linarith [hsum n, hb (i+n)]

theorem halfline_constant (u : ℕ → ℝ) (hb : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (h : ∀ n, 2*u (n+1) = u (n+2)+u n) (n : ℕ) : u n = u 0 := by
  apply le_antisymm
  · exact halfline_max u 1 (fun i => (hb i).2) (fun i => (h i).le) (Nat.zero_le n)
  · exact neg_le_neg_iff.mp (halfline_max (fun i => -u i) 0 (fun i => neg_nonpos.mpr (hb i).1)
      (fun i => by linarith [h i]) (Nat.zero_le n))

end LiouvilleProblem.Ray
