import KLP.Kernel.FlatLip
import KLP.Kernel.Mask

/-! A compactly supported Lipschitz bump on the rotation section, obtained
by minimizing the entry distance to the identity over left rotations. -/

open KLP.Haar Set
open scoped KLP.Haar.Borel

set_option autoImplicit false
noncomputable section

namespace KLP.Kernel

private theorem nearest_exists (x : G 7) :
    ∃ k : rotations 7, ∀ l : rotations 7, inc (k.val * x) ≤ inc (l.val * x) := by
  have hc : Continuous (fun k : rotations 7 => inc (k.val * x)) :=
    continuous_inc.comp (continuous_subtype_val.mul continuous_const)
  obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨k, fun l => hk (mem_univ l)⟩

def nearest (x : G 7) : rotations 7 := Classical.choose (nearest_exists x)

def radius (x : G 7) : ℝ := inc ((nearest x).val * x)

theorem radius_le (x : G 7) (k : rotations 7) : radius x ≤ inc (k.val * x) :=
  Classical.choose_spec (nearest_exists x) k

theorem radius_nonneg (x : G 7) : 0 ≤ radius x := inc_nonneg _

@[simp] theorem radius_one : radius 1 = 0 := by
  refine le_antisymm ?_ (radius_nonneg _)
  simpa only [Subgroup.coe_one, one_mul, inc_one] using radius_le 1 1

theorem radius_rotate (k : rotations 7) (x : G 7) : radius (k.val * x) = radius x := by
  apply le_antisymm
  · have h := radius_le (k.val * x) (nearest x * k⁻¹)
    rwa [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, inv_mul_cancel_right] at h
  · have h := radius_le x (nearest (k.val * x) * k)
    rwa [Subgroup.coe_mul, mul_assoc] at h

@[simp] theorem radius_pPart (x : G 7) : radius (pPart x).val = radius x :=
  (radius_rotate (kPart x) (pPart x).val).symm.trans (congrArg radius (factor _))

private theorem radius_diff_le (x y : G 7) : radius x - radius y ≤ 7 * ‖flat x - flat y‖ := by
  let k := nearest y
  refine (sub_le_sub (radius_le x k) (le_refl (radius y))).trans ?_
  change inc (k.val * x) - inc (k.val * y) ≤ _
  refine (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
  rw [sub_sub_sub_cancel_right]
  refine (mul_left_diff _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (size_rotation k)) (norm_nonneg _)

theorem radius_diff (x y : G 7) : |radius x - radius y| ≤ 7 * ‖flat x - flat y‖ := by
  rw [abs_sub_le_iff]
  exact ⟨radius_diff_le x y, by rw [norm_sub_rev]; exact radius_diff_le y x⟩

theorem radius_lip : FlatLip radius :=
  flatLip_of_bound (by norm_num : (0:ℝ) ≤ 7) radius_diff

theorem radius_compact (B : ℝ) : IsCompact {x : G 7 | radius x ≤ B} := by
  refine ((rotations_compact 7).mul (compact_inc B)).of_isClosed_subset
    (isClosed_le radius_lip.cont continuous_const) ?_
  intro x hx
  exact ⟨(nearest x).val⁻¹, (rotations 7).inv_mem (nearest x).property,
    (nearest x).val * x,hx,inv_mul_cancel_left _ _⟩

theorem radius_compactP (B : ℝ) : IsCompact {p : positive 7 | radius p.val ≤ B} :=
  (positive_closed 7).isClosedEmbedding_subtypeVal.isCompact_preimage (radius_compact B)

theorem flat_injective : Function.Injective flat := by
  intro x y h
  exact (Matrix.SpecialLinearGroup.ext_iff _ _).mpr
    (fun i j => congrFun (congrFun h i) j)

theorem radius_zero {p : positive 7} (hp : radius p.val = 0) : p = 1 := by
  have hx : (nearest p.val).val * p.val = 1 :=
    flat_injective (sub_eq_zero.mp (norm_eq_zero.mp hp))
  have hk : p.val ∈ rotations 7 := by
    rw [mul_eq_one_iff_inv_eq.mp hx |>.symm]
    exact (rotations 7).inv_mem (nearest p.val).property
  exact Subtype.ext (rotation_positive_eq_one hk p.property)

theorem small_radius {U : Set (positive 7)} (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : positive 7, radius p.val ≤ 2*ε → p ∈ U := by
  let K := {p : positive 7 | radius p.val ≤ 1} ∩ Uᶜ
  have hk : IsCompact K := (radius_compactP 1).inter_right hU.isClosed_compl
  by_cases hn : K.Nonempty
  · obtain ⟨p,hp,hm⟩ := hk.exists_isMinOn hn
      (radius_lip.cont.comp continuous_subtype_val).continuousOn
    have hpos := lt_of_le_of_ne (radius_nonneg p.val)
      (fun he => hp.2 ((radius_zero he.symm).symm ▸ h1))
    refine ⟨radius p.val / 4, by positivity, fun q hq => ?_⟩
    have hp1 : radius p.val ≤ 1 := hp.1
    by_contra hu
    have he : radius p.val ≤ radius q.val := hm (show q ∈ K from ⟨by
      change radius q.val ≤ 1
      linarith,hu⟩)
    linarith
  refine ⟨1/2, by norm_num, fun q hq => ?_⟩
  by_contra hu
  exact hn ⟨q,show radius q.val ≤ 1 by linarith,hu⟩

def radial (ε U : ℝ) (x : G 7) := mask U (radius x / ε)

theorem radial_lip {ε : ℝ} (hε : 0 < ε) (U : ℝ) : FlatLip (radial ε U) := by
  refine flatLip_of_bound (by positivity : 0 ≤ 7 / ε) fun x y => ?_
  rw [Real.norm_eq_abs]
  refine (mask_diff _ _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hε, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (radius_diff _ _) hε.le

theorem radial_support {ε U : ℝ} (hε : 0 < ε) {x : G 7}
    (hx : radial ε U x ≠ 0) : radius x ≤ (U + 1)*ε := by
  by_contra! he
  exact hx (mask_zero ((le_div_iff₀ hε).mpr he.le))

theorem radial_compact {ε : ℝ} (hε : 0 < ε) (U : ℝ) : HasCompactSupport (radial ε U) :=
  HasCompactSupport.of_support_subset_isCompact (radius_compact ((U+1)*ε))
    fun _ => radial_support hε

end KLP.Kernel
