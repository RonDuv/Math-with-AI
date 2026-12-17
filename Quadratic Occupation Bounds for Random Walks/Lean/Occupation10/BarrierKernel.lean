import Occupation10.BarrierMean

/-! A sum of radial kernels, its far-field bound, and its loss in a marked block. -/
set_option autoImplicit false
open scoped Classical
noncomputable section

namespace Occupation10.Barrier
variable {G : Type} [Group G] {S : Finset G} {v : G →₀ ℝ}
  {a b t δ : ℝ} {W : ℝ → ℝ} {m : ℕ}

def U (v : G →₀ ℝ) (b : ℝ) (W : ℝ → ℝ) (x : G) : ℝ :=
  ∑ y ∈ dball v b, W (‖rho (y⁻¹ * x) v - v‖^2)

theorem U_nonneg (hw : ∀ r : ℝ, 0 ≤ r → 0 ≤ W r ∧ W r ≤ 1) (x : G) :
    0 ≤ U v b W x :=
  Finset.sum_nonneg (fun _ _ => (hw _ (sq_nonneg _)).1)

theorem U_upper (hv : ‖v‖ = 1) (hab : a ≤ b) (hb : b ≤ 1) (hd : 0 ≤ δ)
    (hw : ∀ r : ℝ, 0 ≤ r → 0 ≤ W r ∧ W r ≤ 1)
    (hfar : ∀ d : ℝ, a ≤ d → W (d^2) ≤ δ) :
    U v b W 1 ≤ (dball v a).card + (dball v b).card * δ := by
  have hsub : dball v a ⊆ dball v b := fun _ h =>
    (member hv hb).mpr ((dball_disp h).trans hab)
  calc
    _ ≤ ∑ y ∈ dball v b, ((if y ∈ dball v a then 1 else 0) + δ) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [mul_one, disp_inv]
      split
      · exact (hw _ (sq_nonneg _)).2.trans (le_add_of_nonneg_right hd)
      · next h =>
        rw [member hv (hab.trans hb)] at h
        rw [zero_add]
        exact hfar _ (lt_of_not_ge h).le
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hsub]
      simp [nsmul_eq_mul]

theorem many_centers (hv : ‖v‖ = 1) (hb : b ≤ 1) (htb : t ≤ b/2)
    {x : G} (hx : ‖rho x v - v‖ ≤ b/2) (hd : 0 ≤ δ) :
    (dball v t).card * δ ≤
      ∑ y ∈ dball v b, if ‖rho (y⁻¹ * x) v - v‖ ≤ t then δ else 0 := by
  have hmap : (dball v t).image (x * ·) ⊆ dball v b := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact (member hv hb).mpr ((disp_mul_le v x w).trans
      (by linarith only [hx, htb, dball_disp hw]))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum_of_injOn (x * ·) (mul_right_injective _).injOn hmap ?_ ?_
  · intro w hw
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, disp_inv, ite_eq_left (dball_disp hw)]
  · intro y _ _
    split
    · exact hd
    · exact le_rfl

theorem U_drop (hv : ‖v‖ = 1) (hb : b ≤ 1) (htb : t ≤ b/2) (hd : 0 ≤ δ)
    (hloss : ∀ g : G, ‖rho g v - v‖ ≤ 2*b →
      block S m (fun z => W (‖rho (g*z) v - v‖^2)) ≤
        W (‖rho g v - v‖^2) - (if ‖rho g v - v‖ ≤ t then δ else 0))
    (x : G) (hx : ‖rho x v - v‖ ≤ b/2) :
    block S m (fun z => U v b W (x*z)) ≤ U v b W x - (dball v t).card * δ := by
  refine le_trans ?_ (sub_le_sub_left (many_centers hv hb htb hx hd) _)
  unfold U
  rw [block_sum m _ (fun y z => W (‖rho (y⁻¹ * (x*z)) v - v‖^2)), ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y hy => ?_
  have hy' : ‖rho (y⁻¹*x) v - v‖ ≤ 2*b := by
    apply (disp_mul_le v y⁻¹ x).trans
    rw [disp_inv]
    linarith only [dball_disp hy, hx, norm_nonneg (rho x v - v)]
  simpa only [mul_assoc] using hloss _ hy'

end Occupation10.Barrier
