import Occupation10.Smoothing
import Occupation10.CovMean

/-! The first moment of the increase of squared displacement. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
noncomputable section
namespace Occupation10
open Cov (mean_block block_right)
variable {G : Type} [Group G] {S : Finset G}

/-- Monotonicity needs to hold only on the words actually used in a block. -/
theorem block_word_le (S : Finset G) (n : ℕ) {f g : G → ℝ}
    (h : ∀ w : List G, (∀ s ∈ w, s ∈ S) → w.length = n → f w.prod ≤ g w.prod) :
    block S n f ≤ block S n g := by
  induction n generalizing f g with
  | zero => exact h [] (by simp) rfl
  | succ n ih =>
    rw [block, block]
    refine avg_mono fun s hs => ih (f := fun x => f (s*x)) (g := fun x => g (s*x)) ?_
    intro w hw hl
    apply h (s :: w)
    · exact fun t ht => (List.mem_cons.mp ht).elim (fun h => h.symm ▸ hs) (hw _)
    · simp [hl]

def delta (v : G →₀ ℝ) (x z : G) : ℝ :=
  ‖rho (x*z) v - v‖^2 - ‖rho x v - v‖^2

def direction (v : G →₀ ℝ) (x : G) : G →₀ ℝ := v - rho x⁻¹ v

theorem direction_norm (v : G →₀ ℝ) (x : G) :
    ‖direction v x‖ = ‖rho x v - v‖ := by rw [direction, norm_sub_rev, disp_inv]

theorem delta_eq (v : G →₀ ℝ) (x z : G) :
    delta v x z = ‖rho z v - v‖^2 + 2 * ⟪direction v x, rho z v - v⟫_ℝ := by
  have h : rho x (direction v x) = rho x v - v := by
    rw [direction, map_sub]
    change _ - (rho x * rho x⁻¹) v = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hsum : rho (x*z) v - v = rho x (direction v x + (rho z v - v)) := by
    rw [map_add, h, map_sub, map_mul]
    change rho x (rho z v) - v = rho x v - v + (rho x (rho z v) - rho x v)
    abel
  rw [delta, hsum, LinearIsometryEquiv.norm_map, norm_add_sq_real, direction_norm]
  ring

theorem delta_avg (S : Finset G) (v : G →₀ ℝ) (x : G) (hS : Marks S) :
    avg S (delta v x) =
      energy S v + 2 * ⟪direction v x, move S v - v⟫_ℝ := by
  have heq : delta v x = fun z =>
      ‖rho z v - v‖^2 + 2 * ⟪direction v x, rho z v - v⟫_ℝ :=
    funext (delta_eq v x)
  rw [heq, avg_add, avg_mul, move_sub hS, real_inner_smul_right, inner_sum, energy]
  congr 2
  rw [avg, div_eq_inv_mul]

theorem one_drift (hS : Marks S) {v : G →₀ ℝ} {b : ℝ} (_hb : 0 < b)
    (hdef : defect S v * b^2 ≤ (1/1000:ℝ)^2 * (energy S v)^2)
    (x : G) (hx : ‖rho x v - v‖ ≤ 3*b) :
    49/50 * energy S v ≤ avg S (delta v x) ∧ avg S (delta v x) ≤ 2 * energy S v := by
  have he := energy_nonneg S v
  have hs : ‖move S v - v‖ * b ≤ 1/1000 * energy S v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow]
    exact hdef
  have h := abs_real_inner_le_norm (direction v x) (move S v - v)
  rw [direction_norm] at h
  have hi := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  rw [delta_avg S v x hS]
  constructor <;> linarith only [hi.1, hi.2, hs, he]

theorem short_word {m : ℕ} {v : G →₀ ℝ} (w : List G)
    (hw : ∀ s ∈ w, s ∈ S) (hl : w.length ≤ m) :
    ‖rho w.prod v - v‖^2 ≤ ((m:ℝ)^2 * S.card) * energy S v := by
  have he := energy_nonneg S v
  have hs := pow_le_pow_left₀ (norm_nonneg _) (word_displacement v w hw) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at hs
  apply hs.trans
  gcongr

theorem block_drift (hS : Marks S) {v : G →₀ ℝ} {b : ℝ} (hb : 0 < b)
    (hdef : defect S v * b^2 ≤ (1/1000:ℝ)^2 * (energy S v)^2)
    {m : ℕ} (hm : ((m:ℝ)^2 * S.card) * energy S v ≤ b^2)
    (x : G) (hx : ‖rho x v - v‖ ≤ 2*b) :
    49/50 * (m * energy S v) ≤ block S m (delta v x) ∧
      block S m (delta v x) ≤ 2 * (m * energy S v) := by
  have he := energy_nonneg S v
  suffices ∀ j : ℕ, j ≤ m →
      49/50 * (j * energy S v) ≤ block S j (delta v x) ∧
      block S j (delta v x) ≤ 2 * (j * energy S v) from this m le_rfl
  intro j hj
  induction j with
  | zero => simp [block, delta]
  | succ j ih =>
    have hjm := Nat.le_of_succ_le hj
    obtain ⟨h1, h2⟩ := ih hjm
    let inc (z : G) := avg S (delta v (x*z))
    have hinc (w : List G) (hw : ∀ s ∈ w, s ∈ S) (hl : w.length = j) :
        49/50 * energy S v ≤ inc w.prod ∧ inc w.prod ≤ 2 * energy S v := by
      have hw' := short_word (v := v) w hw (hl.le.trans hjm)
      have hl' := le_of_sq_le_sq (hw'.trans hm) hb.le
      exact one_drift hS hb hdef _ ((disp_mul_le v x w.prod).trans
        (by linarith only [hx, hl']))
    have hL := block_word_le S j (f := fun _ => 49/50 * energy S v) (g := inc)
      (fun w hw hl => (hinc w hw hl).1)
    have hU := block_word_le S j (f := inc) (g := fun _ => 2 * energy S v)
      (fun w hw hl => (hinc w hw hl).2)
    rw [(mean_block hS j).const] at hL hU
    have hstep : (fun z => avg S (fun s => delta v x (z*s))) =
        fun z => delta v x z + inc z := by
      funext z
      have aux (s : G) : delta v x (z*s) = delta v x z + delta v (x*z) s := by
        simp only [delta, mul_assoc]
        ring
      simp only [aux, avg_add, avg_const hS.1, inc]
    rw [block_right, hstep, (mean_block hS j).add, Nat.cast_succ]
    constructor <;> linarith only [h1, h2, hL, hU]

end Occupation10
