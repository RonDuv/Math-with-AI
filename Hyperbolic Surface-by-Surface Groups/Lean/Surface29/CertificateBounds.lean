import Surface29.CertificateBase

/-! Exact finite search domain, deduced from the two meeting inequalities alone. -/
set_option autoImplicit false
namespace Surface29.Certificate

theorem norm_nonneg (x y : ℤ) : 0 ≤ N x y := by
  unfold N
  nlinarith only [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]

/-- A strict estimate using 23 < (24/5)², without real square roots. -/
theorem meets_bound {a n : ℤ} (ha : 0 < a) (hm : Meets a n) :
    25 * n < (4 * a + 24)^2 := by
  unfold Meets at hm
  by_contra! h
  have hh : 0 ≤ 25 * (n + 23) - 16 * a * a := by nlinarith
  rw [max_eq_left hh] at hm
  let t := 25 * n - (4 * a + 24)^2
  have ht : 0 ≤ t := sub_nonneg.mpr h
  have hsum :
      (25 * (n + 23) - 16 * a * a)^2 - 57500 * n =
        t^2 + (384 * a + 2) * t + 64 * a^2 + 384 * a + 1 := by
    dsimp [t]
    ring
  have hp := mul_nonneg (show 0 ≤ 384 * a + 2 by omega) ht
  nlinarith only [hsum, hm, hp, sq_nonneg t, sq_nonneg a, ha]

theorem small_component {x : ℤ} (hx : 3 * x^2 < 256) :
    -9 ≤ x ∧ x ≤ 9 := by
  constructor
  · by_contra! h
    have h1 : x ≤ -10 := by omega
    nlinarith only [h1, hx, sq_nonneg (x + 10)]
  · by_contra! h
    have h1 : 10 ≤ x := by omega
    nlinarith only [h1, hx, sq_nonneg (x - 10)]

/-- Centering at y = −a reduces the box to 23 × 19 × 19 candidate triples. -/
theorem live_box {s : Form} (hs : Live s) :
    (1 ≤ s.a ∧ s.a ≤ 23) ∧ (-9 ≤ s.x ∧ s.x ≤ 9) ∧
    (-9 ≤ s.y + s.a ∧ s.y + s.a ≤ 9) := by
  obtain ⟨ha, _, h₁, h₂⟩ := hs
  have hsum : N s.x s.y + N s.x (s.y + 2 * s.a) =
      2 * (N s.x (s.y + s.a) + s.a^2) := by
    unfold N
    ring
  have h : 25 * (N s.x (s.y + s.a) + s.a^2) < (4 * s.a + 24)^2 := by
    linarith only [hsum, meets_bound ha h₁, meets_bound ha h₂]
  have h23 : s.a ≤ 23 := by
    by_contra! h24
    have hp := mul_nonneg (show 0 ≤ s.a - 24 by omega) (show 0 ≤ 9 * s.a + 24 by omega)
    nlinarith only [hp, h, norm_nonneg s.x (s.y + s.a)]
  have h64 : N s.x (s.y + s.a) < 64 := by
    nlinarith only [h, sq_nonneg (3 * s.a - 32)]
  unfold N at h64
  refine ⟨⟨by omega, h23⟩, small_component ?_, small_component ?_⟩
  · nlinarith only [h64, sq_nonneg (s.x + 2 * (s.y + s.a))]
  · nlinarith only [h64, sq_nonneg (2 * s.x + s.y + s.a)]

def cell (i j k : ℕ) : Form :=
  let a := (i : ℤ) + 1
  let x := (j : ℤ) - 9
  let y := (k : ℤ) - 9 - a
  ⟨a, x, y, (N x y - 23) / a⟩

theorem live_cell {s : Form} (h : Live s) :
    ∃ i < 23, ∃ j < 19, ∃ k < 19, cell i j k = s := by
  obtain ⟨⟨ha, ha'⟩, ⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := live_box h
  refine ⟨(s.a - 1).toNat, by omega, (s.x + 9).toNat, by omega,
    (s.y + s.a + 9).toNat, by omega, ?_⟩
  have ha₁ : (↑(s.a - 1).toNat : ℤ) + 1 = s.a := by omega
  have hx₁ : (↑(s.x + 9).toNat : ℤ) - 9 = s.x := by omega
  have hy₁ : (↑(s.y + s.a + 9).toNat : ℤ) - 9 - s.a = s.y := by omega
  unfold cell
  dsimp only
  rw [ha₁, hx₁, hy₁, ← h.2.1, Int.mul_ediv_cancel_left _ (by omega)]

end Surface29.Certificate
