import Occupation10.Moments
import Occupation10.Radial

/-! An inverse power of squared distance loses mass on a small displacement ball. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
noncomputable section
namespace Occupation10
open Cov (mean_block)
variable {G : Type} [Group G] {S : Finset G} {m : ℕ} {v : G →₀ ℝ}

private theorem scalar_fall {A B H D : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hA : 49/50 * H ≤ A) (hB : B ≤ 17/10 * H * D) :
    1 - A/D/32 + 11/640*(B/D^2) ≤ 1 - H/(1000 * D) := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hA hD.le, hB, mul_pos hH hD]

private theorem weight_fall {t q H : ℝ} (ht : 0 < t) (hq : 0 ≤ q) (hH : 0 < H) :
    weight t q * (1 - H/(1000*(t^2+q))) ≤
      weight t q - (if q ≤ t^2 then H/(4000*t^2) else 0) := by
  have hw := (weight_bounds ht hq).1
  rw [mul_sub, mul_one, sub_le_sub_iff_left]
  split
  · rename_i hn
    have hx := weight_near ht hq hn
    calc
      _ = 1/2 * (H/(1000*(t^2+t^2))) := by ring
      _ ≤ _ := by gcongr
  · positivity

private theorem block_div (hS : Marks S) (m : ℕ) (f : G → ℝ) (d : ℝ) :
    block S m (fun z => f z / d) = block S m f / d := by
  simp only [div_eq_inv_mul, (mean_block hS m).mul]

theorem block_fall (hS : Marks S) (hm : 1 ≤ m) (he : 0 < energy S v)
    (hv : BlockVariance S m v)
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (htb : t ≤ b/2)
    (hdef : defect S v * b^2 ≤ (1/1000:ℝ)^2 * (energy S v)^2)
    (hshort : ((m:ℝ)^2 * S.card) * energy S v ≤ t^2/1000000)
    (hsmall : ((m:ℝ)^2 * S.card)^2 * energy S v ≤ t^2/2000)
    (x : G) (hx : ‖rho x v - v‖ ≤ 2*b) :
    block S m (fun z => weight t (‖rho (x*z) v - v‖^2)) ≤
      weight t (‖rho x v - v‖^2) -
        (if ‖rho x v - v‖ ≤ t then m * energy S v / (4000 * t^2) else 0) := by
  let q := ‖rho x v - v‖^2
  let H := (m:ℝ)*energy S v
  have hq : 0 ≤ q := sq_nonneg _
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hH : 0 < H := mul_pos hmp he
  have hD : 0 < t^2 + q := by positivity
  have hm' : ((m:ℝ)^2 * S.card) * energy S v ≤ b^2 := by
    have hu : t ≤ b := by linarith
    linarith only [hshort, pow_le_pow_left₀ ht.le hu 2, sq_nonneg b]
  have h1 := (block_drift hS hb hdef hm' x hx).1
  have h2 := block_sq hS hv hm hsmall x
  have hstep := block_word_le S m (f := fun z => weight t (‖rho (x*z) v - v‖^2))
    (g := fun z => weight t q * (1 - delta v x z / (t^2+q) / 32 +
        11/640 * (delta v x z)^2 / (t^2+q)^2)) (fun w hw hl => by
      have hh := delta_abs ht x w.prod ((short_word (v := v) w hw hl.le).trans hshort)
      have hw' := weight_step ht hq hh
      rw [div_pow, ← mul_div_assoc] at hw'
      rw [show q + delta v x w.prod = ‖rho (x*w.prod) v - v‖^2 by unfold delta q; ring] at hw'
      exact hw')
  rw [(mean_block hS m).mul, (mean_block hS m).add, (mean_block hS m).sub,
    (mean_block hS m).const, block_div hS, block_div hS, block_div hS,
    (mean_block hS m).mul, mul_div_assoc] at hstep
  refine hstep.trans ((mul_le_mul_of_nonneg_left (scalar_fall hH hD h1 h2)
    (weight_bounds ht hq).1).trans ?_)
  have hw' := weight_fall ht hq hH
  simp only [show q ≤ t^2 ↔ ‖rho x v - v‖ ≤ t from sq_le_sq₀ (norm_nonneg _) ht.le] at hw'
  exact hw'

end Occupation10
