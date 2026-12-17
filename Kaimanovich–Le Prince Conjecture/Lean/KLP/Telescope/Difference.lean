import KLP.Telescope.Split
import KLP.Telescope.Radius

/-! The discrepancy vanishes off a fixed annulus after scaling by the suffix length. -/
open KLP.Haar KLP.Exterior KLP.Shell KLP.Prefix KLP.Moving
set_option autoImplicit false
noncomputable section
namespace KLP.Telescope

variable {Γ : Subgroup (G 7)} {R L D : ℝ} {n p : ℕ}
    {w : Walk Γ R L} {g : G 7} {a : Pair} {k l : K}

theorem path_time (ha : a ∈ paths w n g) (k : K) :
    tOut a.1 k = tOut g k - sigma a.2 (act g⁻¹ k) := by
  have hg := ((path_iff w n g a).mp ha).2
  rw [← hg,tOut_mul,tOut_input a.2,mul_inv_rev,act_mul,add_sub_cancel_right]

theorem path_rate (ha : a ∈ paths w n g) (k : K) :
    ‖rate R (tOut g k) - rate R (tOut a.1 k)‖ ≤ 28 := by
  have hs := ((path_iff w n g a).mp ha).1.2
  have he : tOut g k = tOut a.1 k + sigma a.2 (act g⁻¹ k) :=
    (eq_sub_iff_add_eq.mp (path_time ha k)).symm
  rw [he,rate_add,add_sub_cancel_left]
  simpa only [mul_one] using rate_norm w.R_pos (x:=1) (by
    rw [mul_one]
    exact (norm_sigma_le _ _).trans (w.step_size hs) :
      ‖sigma a.2 (act g⁻¹ k)‖ ≤ 7*R*1)

theorem path_close (ha : a ∈ paths w n g) {d : ℝ} (h : Close w g k l d) :
    ‖tOut a.1 k - tOut a.1 l‖ ≤ 2*d := by
  rw [path_time ha,path_time ha,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h.1 (h.2 _ ((path_iff w n g a).mp ha).1.2))

def discrepancy (w : Walk Γ R L) (n p : ℕ) (D : ℝ) (B : Cell) : Mask :=
  post w n (near R D p B) - near R D (p-1) B

theorem discrepancy_eval (B : Cell) :
    discrepancy w n p D B g k =
      post w n (near R D p B) g k - near R D (p-1) B g k := rfl

theorem discrepancy_le (hg : g ∈ w.products (n+1)) (B : Cell) :
    |discrepancy w n p D B g k| ≤ 1 := by
  rw [discrepancy_eval,abs_le]
  have h₁ := post_unit w hg (b:=near R D p B) (k:=k) fun _ _ => near_unit _ _ _
  have h₂ := near_unit (R:=R) (p:=p-1) (D:=D) B g k
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem discrepancy_lip (hg : g ∈ w.products (n+1)) (hR : 1 ≤ R)
    (hp : 2 ≤ p) (hD : 1 ≤ D) (B : Cell) {d : ℝ} (h : Close w g k l d) :
    |discrepancy w n p D B g k - discrepancy w n p D B g l| ≤ 12*d := by
  have h₁ : |post w n (near R D p B) g k - post w n (near R D p B) g l| ≤ 8*d := by
    refine post_diff w hg fun a ha => ?_
    exact (near_lip (by omega) hD hR B _ _ _).trans (by linarith [path_close ha h])
  have h₂ := (near_lip (p:=p-1) (by omega) hD hR B g k l)
  rw [discrepancy_eval,discrepancy_eval,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith [h.1])

def annulus (D : ℝ) := {x : Weight 7 | D/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 3*D}

theorem discrepancy_support (hg : g ∈ w.products (n+1)) (hp : 2 ≤ p) (hD : 112 ≤ D)
    {B : Cell} (h : discrepancy w n p D B g k ≠ 0) :
    scaled R p B (tOut g k) ∈ annulus D := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < D := by linarith
  have hm : 2 * D ≤ D*p := by linarith [mul_le_mul_of_nonneg_left hp' hd.le]
  have hp₁ : 0 < p := by omega
  have hp₂ : 0 < p-1 := by omega
  have he : D * ((p-1:ℕ):ℝ) = D*p - D := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [discrepancy_eval,sub_ne_zero] at h
  change D/4 ≤ ‖scaled R p B (tOut g k)‖ ∧ ‖scaled R p B (tOut g k)‖ ≤ 3*D
  rw [le_scaled hp₁,scaled_le hp₁]
  constructor
  · by_contra! hx
    apply h
    rw [near_one hp₂ hd (by linarith)]
    refine post_const w hg fun a ha => near_one hp₁ hd ?_
    have ht := norm_sub_le_norm_sub_add_norm_sub (rate R (tOut a.1 k))
      (rate R (tOut g k)) (label B)
    rw [norm_sub_rev (rate R (tOut a.1 k)) (rate R (tOut g k))] at ht
    linarith [path_rate ha k]
  · by_contra! hx
    apply h
    rw [near_zero hp₂ hd (by linarith)]
    refine post_const w hg fun a ha => near_zero hp₁ hd ?_
    have ht := norm_sub_le_norm_sub_add_norm_sub (rate R (tOut g k))
      (rate R (tOut a.1 k)) (label B)
    linarith [path_rate ha k]

end KLP.Telescope
