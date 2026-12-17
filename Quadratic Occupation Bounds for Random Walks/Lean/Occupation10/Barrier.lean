import Occupation10.BarrierKernel

/-! The radial barrier forces more than quadratic expansion of displacement balls. -/
set_option autoImplicit false
open scoped Classical
noncomputable section

namespace Occupation10
open Barrier

theorem barrier_growth {G : Type} [Group G] [Infinite G] {S : Finset G} (hS : Marks S)
    (m : ℕ) (v : G →₀ ℝ) (hv : ‖v‖ = 1) (b t H : ℝ) (hb : 0 < b) (hb1 : b ≤ 1/2)
    (ht : 0 < t) (htb : t ≤ b/2) (hH : 0 < H)
    (hgen : ∀ s ∈ S, ‖rho s v - v‖ ≤ b / 10000000)
    (W : ℝ → ℝ) (hw : ∀ t' : ℝ, 0 ≤ t' → 0 ≤ W t' ∧ W t' ≤ 1)
    (hfar : ∀ d : ℝ, b / 10000000 ≤ d → W (d^2) ≤ 1 / 1000000)
    (hdr : ∀ x : G, ‖rho x v - v‖ ≤ b →
      block S m (fun z => ‖rho (x*z) v - v‖^2) ≤ ‖rho x v - v‖^2 + 2 * H)
    (hloss : ∀ x : G, ‖rho x v - v‖ ≤ 2*b →
      block S m (fun z => W (‖rho (x*z) v - v‖^2)) ≤
        W (‖rho x v - v‖^2) - (if ‖rho x v - v‖ ≤ t then H / (4000 * t^2) else 0)) :
    2 * (b/t)^2 * (dball v t).card ≤ (dball v b).card := by
  have hb' : b ≤ 1 := by linarith
  have hsize : (1000000 : ℝ) * (dball v (b / 10000000)).card ≤ (dball v b).card := by
    exact_mod_cast pack hS hv (by positivity) hb' hgen 1000000 (by push_cast; linarith)
  have hupper := U_upper hv (by linarith : b / 10000000 ≤ b) hb' (by norm_num) hw hfar
  have h1 : 1 ∈ dball v t := (member hv (by linarith)).mpr (by rw [disp_one]; exact ht.le)
  have hm : (0 : ℝ) < (dball v t).card := by exact_mod_cast Finset.card_pos.mpr ⟨1,h1⟩
  let c := (dball v t).card / (16000 * t^2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlow : c * (b/2)^2 ≤ U v b W 1 := by
    apply comparison hS hv (by positivity) (by linarith) m _ c H hc hH (U_nonneg hw)
    · exact fun x hx => hdr x (hx.trans (by linarith))
    · intro x hx
      rw [show 4*c*H = (dball v t).card * (H / (4000*t^2)) by
        dsimp only [c]
        field_simp
        ring]
      exact U_drop hv hb' htb (by positivity) hloss x hx
  have heq : 2 * (b/t)^2 * (dball v t).card = 128000 * (c * (b/2)^2) := by
    dsimp only [c]
    field_simp
    ring
  rw [heq]
  linarith only [hlow, hupper, hsize, Nat.cast_nonneg (α := ℝ) (dball v b).card]

end Occupation10
