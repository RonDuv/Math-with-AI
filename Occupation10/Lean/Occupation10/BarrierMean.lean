import Occupation10.BarrierPack

/-! A local minimum principle with a quadratic comparison function. -/
set_option autoImplicit false
open scoped Classical
noncomputable section

namespace Occupation10.Barrier
variable {G : Type} [Group G] {S : Finset G} {v : G →₀ ℝ} {r : ℝ}

theorem block_lower (hS : Marks S) (m : ℕ) {f : G → ℝ} {d : ℝ} (hf : ∀ z, d ≤ f z) :
    d ≤ block S m f := by
  induction m generalizing f with
  | zero => exact hf 1
  | succ m ih =>
    rw [block]
    exact (avg_const hS.1 d).symm.trans_le (avg_mono fun _ _ => ih (fun _ => hf _))

theorem block_mix (m : ℕ) (f g : G → ℝ) (c : ℝ) :
    block S m (fun z => f z + c * g z) = block S m f + c * block S m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [block, ih, avg_add, avg_mul]

theorem block_sum (m : ℕ) (T : Finset G) (f : G → G → ℝ) :
    block S m (fun z => ∑ y ∈ T, f y z) = ∑ y ∈ T, block S m (f y) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [block, ih, avg_sum]

theorem minimum (hS : Marks S) (hv : ‖v‖ = 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (m : ℕ) (F : G → ℝ) (B : ℝ)
    (hout : ∀ x, r < ‖rho x v - v‖ → B ≤ F x)
    (hloss : ∀ x, ‖rho x v - v‖ ≤ r → block S m (fun z => F (x*z)) < F x) :
    B ≤ F 1 := by
  by_contra! hf
  have h1 : 1 ∈ dball v r := (member hv hr1).mpr (by rw [disp_one]; exact hr)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (dball v r) F ⟨1,h1⟩
  have hglobal (z : G) : F x ≤ F (x*z) := by
    by_cases hy : x*z ∈ dball v r
    · exact hmin _ hy
    · rw [member hv hr1] at hy
      exact (hmin 1 h1).trans (hf.le.trans (hout _ (lt_of_not_ge hy)))
  exact (hloss _ (dball_disp hx)).not_ge (block_lower hS m hglobal)

theorem comparison (hS : Marks S) (hv : ‖v‖ = 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (m : ℕ) (U : G → ℝ) (c H : ℝ) (hc : 0 < c) (hH : 0 < H)
    (hU : ∀ x, 0 ≤ U x)
    (hdr : ∀ x, ‖rho x v - v‖ ≤ r →
      block S m (fun z => ‖rho (x*z) v - v‖^2) ≤ ‖rho x v - v‖^2 + 2*H)
    (hloss : ∀ x, ‖rho x v - v‖ ≤ r →
      block S m (fun z => U (x*z)) ≤ U x - 4*c*H) :
    c * r^2 ≤ U 1 := by
  let F (x : G) := U x + c * ‖rho x v - v‖^2
  suffices c * r^2 ≤ F 1 by simpa [F] using this
  apply minimum hS hv hr hr1 m
  · intro x hx
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hx.le 2) hc.le).trans
      (le_add_of_nonneg_left (hU x))
  intro x hx
  dsimp only [F]
  rw [block_mix m (fun z => U (x*z)) (fun z => ‖rho (x*z) v - v‖^2) c]
  linarith only [hloss x hx, mul_le_mul_of_nonneg_left (hdr x hx) hc.le, mul_pos hc hH]

end Occupation10.Barrier
