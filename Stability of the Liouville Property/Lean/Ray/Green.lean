import Ray.Interpolation

/-! The elementary Green kernel on the positive half-line. The input of a source
sequence at index n is placed at the vertex n+1. -/
set_option autoImplicit false
noncomputable section
namespace LiouvilleProblem.Ray

def laplacian (u : ℕ → ℝ) (n : ℕ) := 2*u (n+1) - u n - u (n+2)

def cap (z n : ℕ) : ℝ := ↑(min z (n+1))

theorem cap_nn (z n : ℕ) : 0 ≤ cap z n := Nat.cast_nonneg _
theorem cap_le (z n : ℕ) : cap z n ≤ z := by
  unfold cap
  exact_mod_cast (show min z (n+1) ≤ z from min_le_left _ _)

theorem cap_lap (n j : ℕ) :
    2 * cap (n+1) j - cap n j - cap (n+2) j = if j=n then 1 else 0 := by
  unfold cap
  rcases lt_trichotomy j n with h|h|h
  · rw [ite_eq_right h.ne, min_eq_right (by omega), min_eq_right (by omega),
      min_eq_right (by omega)]
    ring
  · subst j
    rw [ite_eq_left rfl, min_self, min_eq_left (by omega), min_eq_right (by omega)]
    push_cast
    ring
  · rw [ite_eq_right h.ne', min_eq_left (by omega), min_eq_left (by omega),
      min_eq_left (by omega)]
    push_cast
    ring

def green (b : ℕ → ℝ) (z : ℕ) := ∑' n, cap z n * b n

variable {b : ℕ → ℝ} {m : ℝ}

theorem green_hs (hb : ∀ n, 0 ≤ b n) (hs : HasSum b m) (z : ℕ) :
    HasSum (fun n => cap z n * b n) (green b z) :=
  ((hs.mul_left (z:ℝ)).summable.of_nonneg_of_le
    (fun n => mul_nonneg (cap_nn _ _) (hb n))
    (fun n => mul_le_mul_of_nonneg_right (cap_le z n) (hb n))).hasSum

theorem green_le (hb : ∀ n, 0 ≤ b n) (hs : HasSum b m) (z : ℕ) :
    green b z ≤ z * m :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_right (cap_le z n) (hb n))
    (green_hs hb hs z) (hs.mul_left _)

theorem green_bound (hb : ∀ n, 0 ≤ b n) (hs : HasSum b m) {L : ℕ}
    (hL : ∀ n, L ≤ n → b n = 0) (z : ℕ) : green b z ≤ L * m := by
  apply hasSum_le _ (green_hs hb hs z) (hs.mul_left (L:ℝ))
  intro n
  by_cases hn : L ≤ n
  · simp [hL n hn]
  · apply mul_le_mul_of_nonneg_right _ (hb n)
    unfold cap
    exact_mod_cast (show min z (n+1) ≤ L by omega)


theorem green_nn (hb : ∀ n, 0 ≤ b n) (z : ℕ) : 0 ≤ green b z :=
  tsum_nonneg fun n => mul_nonneg (cap_nn _ _) (hb n)

@[simp] theorem green_zero (b : ℕ → ℝ) : green b 0 = 0 := by simp [green,cap]
theorem green_one (hs : HasSum b m) : green b 1 = m := by
  have hh (n : ℕ) : cap 1 n = 1 := by simp [cap]
  simpa [green, hh] using hs.tsum_eq

theorem green_lap (hb : ∀ n, 0 ≤ b n) (hs : HasSum b m) (n : ℕ) :
    laplacian (green b) n = b n := by
  have h := (((green_hs hb hs (n+1)).mul_left 2).sub
    (green_hs hb hs n)).sub (green_hs hb hs (n+2))
  have he : HasSum (fun j => if j = n then b n else 0) (laplacian (green b) n) := by
    apply h.congr_fun
    intro j
    rw [← mul_assoc, ← sub_mul, ← sub_mul, cap_lap]
    by_cases hj : j = n <;> simp [hj]
  exact he.unique (hasSum_ite_eq n (b n))

theorem compare_ray {u v : ℕ → ℝ} (B : ℝ) (h : ∀ i, u i - v i ≤ B)
    (h0 : u 0 ≤ v 0) (hl : ∀ i, laplacian u i ≤ laplacian v i) (z : ℕ) :
    u z ≤ v z := by
  have hc (i : ℕ) :
      2*(u (i+1)-v (i+1)) ≤ (u (i+2)-v (i+2)) + (u i - v i) := by
    have he := hl i
    unfold laplacian at he
    linarith
  have ht := halfline_max (fun i => u i - v i) B h hc (Nat.zero_le z)
  exact sub_nonpos.mp (ht.trans (sub_nonpos.mpr h0))

theorem le_green {u : ℕ → ℝ} (hu : ∀ z, u z ≤ 1) (hz : u 0 = 0)
    (hb : ∀ n, 0 ≤ b n) (hs : HasSum b m) (h : ∀ n, laplacian u n ≤ b n)
    (z : ℕ) : u z ≤ green b z :=
  compare_ray 1 (fun i => (sub_le_self _ (green_nn hb i)).trans (hu i))
    (by rw [hz,green_zero]) (fun i => (h i).trans_eq (green_lap hb hs i).symm) z


/-- With target source a supported up to distance L, the two losses correspond to
earlier and later occurrences of forbidden marks, bounded separately. -/
theorem simple_green {a : ℕ → ℝ} {A : ℝ} {L : ℕ} {u v : ℕ → ℝ}
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ 1) (hv : ∀ z, 0 ≤ v z ∧ v z ≤ 1)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (has : HasSum a A) (hbs : HasSum b m)
    (hL : ∀ n, L ≤ n → a n = 0)
    (hl : ∀ n, laplacian u n = a n * (1-v (n+1)) - b n * u (n+1))
    (hv' : ∀ n, laplacian v n ≤ b n) :
    (1-2*L*m) * A ≤ u 1 := by
  have hA := has.nonneg ha
  have hm := hbs.nonneg hb
  have hut (n : ℕ) : laplacian u n ≤ a n := by
    rw [hl]
    exact (sub_le_self _ (mul_nonneg (hb _) (hu _).1)).trans
      (mul_le_of_le_one_right (ha _) (sub_le_self _ (hv _).1))
  have huc (z : ℕ) : u z ≤ (L:ℝ)*A :=
    (le_green (fun n => (hu n).2) hu0 ha has hut z).trans (green_bound ha has hL z)
  have hvc (z : ℕ) : v z ≤ (z:ℝ)*m :=
    (le_green (fun n => (hv n).2) hv0 hb hbs hv' z).trans (green_le hb hbs z)
  let w (z : ℕ) := (1-L*m) * green a z - L*A * green b z
  have hw (z : ℕ) : w z - u z ≤ L*A := by
    unfold w
    apply (sub_le_self _ (hu z).1).trans
    apply (sub_le_self _ (mul_nonneg (by positivity) (green_nn hb z))).trans
    exact (mul_le_of_le_one_left (green_nn ha z)
      (sub_le_self _ (by positivity))).trans (green_bound ha has hL z)
  have hw' (n : ℕ) : laplacian w n ≤ laplacian u n := by
    have he : laplacian w n = (1-L*m)*a n - L*A*b n := by
      calc
        _ = (1-L*m)*laplacian (green a) n - L*A*laplacian (green b) n := by
          unfold laplacian w
          ring
        _ = _ := by rw [green_lap ha has, green_lap hb hbs]
    rw [he,hl]
    apply sub_le_sub
    · rw [mul_comm]
      by_cases hn : L ≤ n
      · simp [hL n hn]
      · apply mul_le_mul_of_nonneg_left _ (ha n)
        exact sub_le_sub_left ((hvc _).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n+1 ≤ L)) hm)) _
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (huc _) (hb _)
  have hc := compare_ray _ hw (by simp [w, hu0]) hw' 1
  simp only [w, green_one has, green_one hbs] at hc
  linarith

end LiouvilleProblem.Ray
