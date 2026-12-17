import OrderT.RelOverlap

/-! A finite uniform bound for powers of one translation in the shear and swap relations. -/

set_option autoImplicit false
noncomputable section
namespace OrderT
namespace Rel

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Iso" => H ≃ₗᵢ[ℂ] H

theorem swapped_shear (U V W R : Iso)
    (hu : ∀ x, U (W x) = W (U ((V ^ 4) x))) (hv : ∀ x, V (W x) = W (V x))
    (ru : ∀ x, U (R x) = R (V x)) (rv : ∀ x, V (R x) = R (U x)) :
    ∃ T : Iso, (∀ x, T (R x) = R (W x)) ∧
      (∀ x, V (T x) = T (V ((U ^ 4) x))) ∧ (∀ x, U (T x) = T (U x)) := by
  let T := R * W * R⁻¹
  have ht (x : H) : T (R x) = R (W x) := by
    rw [show T = R * W * R⁻¹ from rfl, mul_apply, mul_apply, inv_apply]
  have h4 (x : H) : (U ^ 4) (R x) = R ((V ^ 4) x) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
    simp only [sq_apply, ru]
  refine ⟨T, ht, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := R.surjective x
    rw [ht, rv, hu, h4, rv, ht]
  · intro x
    obtain ⟨y, rfl⟩ := R.surjective x
    rw [ht, ru, hv, ru, ht]

theorem swap_orth (U V R : Iso) (ru : ∀ x, U (R x) = R (V x))
    (rv : ∀ x, V (R x) = R (U x)) {v : H} (hj : v ∈ (joint U V)ᗮ) :
    R v ∈ (joint V U)ᗮ := by
  intro x hx
  obtain ⟨y, rfl⟩ := R.surjective x
  rw [R.inner_map_map]
  apply hj
  rw [joint_mem, rv, ru, R.injective.eq_iff, R.injective.eq_iff] at hx
  exact (joint_mem _ _ _).mpr hx

theorem proj_norm_mono {E L : Submodule ℂ H}
    [E.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : E ≤ L) (x : H) :
    ‖E.starProjection x‖ ≤ ‖L.starProjection x‖ := by
  have hproj : E.starProjection (L.starProjection x) = E.starProjection x :=
    congrArg (fun f : H →L[ℂ] H => f x) (Submodule.starProjection_comp_starProjection_of_le h)
  rw [← hproj]
  exact E.norm_starProjection_apply_le _

variable [CompleteSpace H]

/-- Apply the one-sided estimate also after the swap, so no transport theorem for
the continuous functional calculus is required. -/
theorem gap_on_orthogonal (U V W R : Iso) (hUV : Commute U V)
    (hu : ∀ x, U (W x) = W (U ((V ^ 4) x))) (hv : ∀ x, V (W x) = W (V x))
    (ru : ∀ x, U (R x) = R (V x)) (rv : ∀ x, V (R x) = R (U x))
    (v : H) (ε : ℝ) (hε : 0 ≤ ε) (hW : ‖W v - v‖ ≤ ε) (hR : ‖R v - v‖ ≤ ε)
    (hV : ‖V v - v‖ ≤ ε) (hj : v ∈ (joint U V)ᗮ) : ‖v‖ ≤ 100 * ε := by
  have hleft := oriented U V W hUV hu hv v ε hW hV hj
  obtain ⟨T, ht, htu, htv⟩ := swapped_shear U V W R hu hv ru rv
  have hT : ‖T (R v) - R v‖ ≤ ε := by rw [ht, ← map_sub, R.norm_map]; exact hW
  have hU : ‖U (R v) - R v‖ ≤ ε := by rw [ru, ← map_sub, R.norm_map]; exact hV
  have hright := oriented V U T hUV.symm htu htv (R v) ε hT hU (swap_orth U V R ru rv hj)
  rw [R.norm_map] at hright
  have hdiff : ‖(sector V U).starProjection v - (sector V U).starProjection (R v)‖ ≤ ε := by
    rw [norm_sub_rev, ← map_sub]
    exact ((sector V U).norm_starProjection_apply_le _).trans hR
  have hp : ‖(sector U V).starProjection v‖ ≤ 3/5 * ‖v‖ + 10 * ε := by
    linarith only [hleft, hε]
  have hq : ‖(sector U V)ᗮ.starProjection v‖ ≤ 3/5 * ‖v‖ + 10 * ε := by
    apply (proj_norm_mono (sector_compl U V) v).trans
    exact (norm_le_norm_sub_add _ ((sector V U).starProjection (R v))).trans
      (by linarith only [hdiff, hright])
  have hsq : ‖v‖ ^ 2 ≤ 2 * (3/5 * ‖v‖ + 10 * ε) ^ 2 := by
    rw [Submodule.norm_sq_eq_add_norm_sq_starProjection v (sector U V), two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hp _) (pow_le_pow_left₀ (norm_nonneg _) hq _)
  have hb : 7/10 * ‖v‖ ≤ 3/5 * ‖v‖ + 10 * ε := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hsq, sq_nonneg ‖v‖]
  linarith only [hb]

end Rel

open Rel in
/-- Uniform relative bound from conjugation by a shear and a swap.
No faithfulness or cyclicity hypothesis is used. -/
theorem relative_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U V W R : H ≃ₗᵢ[ℂ] H)
    (hUV : U * V = V * U)
    (hWU : W⁻¹ * U * W = U * V ^ 4) (hWV : W⁻¹ * V * W = V)
    (hRU : R⁻¹ * U * R = V) (hRV : R⁻¹ * V * R = U)
    (v : H) (ε : ℝ) (hε : 0 ≤ ε)
    (hW : ‖W v - v‖ ≤ ε) (hR : ‖R v - v‖ ≤ ε) (hV : ‖V v - v‖ ≤ ε)
    (n : ℕ) : ‖(U ^ n) v - v‖ ≤ 200 * ε := by
  have hu (x : H) : U (W x) = W (U ((V ^ 4) x)) := intertwine W U _ hWU x
  have hv := intertwine W V V hWV
  have ru := intertwine R U V hRU
  have rv := intertwine R V U hRV
  let J := joint U V
  let w := J.starProjection v
  let u := v - w
  obtain ⟨huW, hvW⟩ := (joint_mem U V w).mp (J.starProjection_apply_mem v)
  have hWu : ‖W u - u‖ ≤ ε :=
    (residual_disp J W (projection_equivariant J W (joint_shear U V W 4 hu hv)) v).trans hW
  have hRu : ‖R u - u‖ ≤ ε :=
    (residual_disp J R (projection_equivariant J R (joint_swap U V R ru rv)) v).trans hR
  have hVu : ‖V u - u‖ ≤ ε := by
    change ‖V (v - w) - (v - w)‖ ≤ ε
    rwa [map_sub, hvW, sub_sub_sub_cancel_right]
  have huJ : u ∈ Jᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have huSize := gap_on_orthogonal U V W R hUV hu hv ru rv u ε hε hWu hRu hVu huJ
  have heq : (U ^ n) u - u = (U ^ n) v - v := by
    change (U ^ n) (v - w) - (v - w) = _
    rw [map_sub, pow_fix U huW n, sub_sub_sub_cancel_right]
  rw [← heq]
  refine (norm_sub_le _ _).trans ?_
  rw [(U ^ n).norm_map]
  linarith only [huSize]

end OrderT

