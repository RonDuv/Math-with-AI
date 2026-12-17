import KLP.Kernel.Profile
import KLP.Kernel.FlatLip

/-! Uniform bounds for the two compact offsets in x p y⁻¹, including
independent small left and right changes of the middle increment. -/

open KLP.Haar KLP.Shell KLP.Exterior Set
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

variable {B : ℝ} {x x' y y' : G 7}

theorem profile_between (l r g : G 7) :
    ‖kappa (l * g * r) - kappa g‖ ≤ ‖kappa l‖ + ‖kappa r‖ := by
  simpa only [inv_inv, gauge.inv_norm] using kappa_sandwich l r⁻¹ g

theorem ratio_small_move (hB : 1 ≤ B) (hx : size x ≤ B) (hy : size y⁻¹ ≤ B)
    {u : G 7} (hu : inc u ≤ 1) :
    ‖kappa (x * u * y⁻¹)‖ ≤
      ratioRate (14*B) * (7*B*(‖flat x - flat y‖ + inc u)) := by
  have hb : 1 ≤ 14*B := by linarith
  have hc : size (x * u) ≤ 14*B := by
    refine (size_mul _ _).trans ?_
    calc
      _ ≤ 7 * B * 2 := by
        have := size_nonneg u
        gcongr
        exact size_le_two hu
      _ = _ := by ring
  refine (kappa_ratio hb hc (hy.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left ?_ (ratioRate_nonneg (zero_le_one.trans hb)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flat x) _).trans ?_
  rw [mul_add, add_comm]
  exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
    ((right_move _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (by norm_num)) (inc_nonneg u)))

theorem profile_offset_diff (hB : 1 ≤ B)
    (hx : size x⁻¹ ≤ B) (hy : size y ≤ B) (hx' : size x' ≤ B) (hy' : size y'⁻¹ ≤ B)
    {u v : positive 7} (hu : inc u.val ≤ 1) (hv : inc v.val ≤ 1) (p : positive 7) :
    ‖kappa (x' * (u * p * v).val * y'⁻¹) - kappa (x * p.val * y⁻¹)‖ ≤
      ratioRate (14*B) * (7*B) *
        (‖flat x' - flat x‖ + inc u.val + inc v.val + ‖flat y' - flat y‖) := by
  have hm := profile_between (x' * u.val * x⁻¹) (y * v.val * y'⁻¹) (x * p.val * y⁻¹)
  simp only [← mul_assoc,inv_mul_cancel_right] at hm
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← mul_assoc, ← mul_assoc]
  refine hm.trans ((add_le_add (ratio_small_move hB hx' hx hu)
    (ratio_small_move hB hy hy' hv)).trans_eq ?_)
  rw [norm_sub_rev (flat y)]
  ring

structure OffsetBounds (K : Set (G 7)) (D : ℝ) : Prop where
  one_le : 1 ≤ D
  close : ∀ x ∈ K, ∀ y ∈ K, ∀ p : positive 7,
    ‖kappa (x * p.val * y⁻¹) - kappa p.val‖ ≤ D
  move : ∀ x ∈ K, ∀ y ∈ K, ∀ {u v : positive 7}, inc u.val ≤ 1 → inc v.val ≤ 1 →
    ∀ p : positive 7, ‖kappa (x * (u * p * v).val * y⁻¹) - kappa p.val‖ ≤ D
  diff : ∀ x ∈ K, ∀ y ∈ K, ∀ x' ∈ K, ∀ y' ∈ K,
    ∀ {u v : positive 7}, inc u.val ≤ 1 → inc v.val ≤ 1 → ∀ p : positive 7,
      ‖kappa (x' * (u*p*v).val * y'⁻¹) - kappa (x * p.val * y⁻¹)‖ ≤
        D * (‖flat x' - flat x‖ + inc u.val + inc v.val + ‖flat y' - flat y‖)

theorem exists_offset_bounds {K : Set (G 7)} (hK : IsCompact K) : ∃ D, OffsetBounds K D := by
  obtain ⟨B,hB,hb⟩ := compact_sizes hK
  obtain ⟨H,hH,hh⟩ := compact_bound hK continuous_kappa
  let D := max (H + H + 2 * profileRate 2) (ratioRate (14*B) * (7*B))
  have hr := profileRate_nonneg (by norm_num : (0:ℝ) ≤ 2)
  have hd : H + H + 2 * profileRate 2 ≤ D := le_max_left _ _
  have hd' : ratioRate (14*B) * (7*B) ≤ D := le_max_right _ _
  refine ⟨D, by linarith, fun x hx y hy p => ?_, fun x hx y hy u v hu hv p => ?_,
    fun x hx y hy x' hx' y' hy' u v hu hv p => ?_⟩
  · exact (kappa_sandwich _ _ _).trans (by linarith [hh x hx, hh y hy])
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (kappa (u*p*v).val) _).trans
      ((add_le_add (kappa_sandwich _ _ _) (kappa_move hu hv p)).trans ?_)
    linarith [hh x hx, hh y hy, mul_le_mul_of_nonneg_left
      (add_le_add hu hv) hr]
  exact (profile_offset_diff hB (hb x hx).2 (hb y hy).1 (hb x' hx').1 (hb y' hy').2 hu hv p).trans
    (mul_le_mul_of_nonneg_right hd' (by have := inc_nonneg u.val; have := inc_nonneg v.val; positivity))

end KLP.Kernel
