import OrderT.RelConjugate
import OrderT.RelSector

/-! Orthogonality of the sheared, low-frequency pieces. -/

set_option autoImplicit false

noncomputable section
namespace OrderT.Rel
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Iso" => H ≃ₗᵢ[ℂ] H
local notation "Op" => H →L[ℂ] H

theorem projected_disp (E : Submodule ℂ H) [E.HasOrthogonalProjection] (T : Iso)
    (hT : ∀ x, E.starProjection (T x) = T (E.starProjection x)) (v : H) :
    ‖T (E.starProjection v) - E.starProjection v‖ ≤ ‖T v - v‖ := by
  rw [← hT, ← map_sub]
  exact E.norm_starProjection_apply_le _

theorem residual_disp (E : Submodule ℂ H) [E.HasOrthogonalProjection] (T : Iso)
    (hT : ∀ x, E.starProjection (T x) = T (E.starProjection x)) (v : H) :
    ‖T (v - E.starProjection v) - (v - E.starProjection v)‖ ≤ ‖T v - v‖ := by
  have h := Eᗮ.norm_starProjection_apply_le (T v - v)
  rw [Submodule.starProjection_orthogonal_val, map_sub, hT] at h
  rw [map_sub]
  convert h using 2
  abel

theorem proj_joint_orth (U V : Iso) (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (hU : ∀ x, E.starProjection (U x) = U (E.starProjection x))
    (hV : ∀ x, E.starProjection (V x) = V (E.starProjection x))
    {v : H} (hv : v ∈ (joint U V)ᗮ) : E.starProjection v ∈ (joint U V)ᗮ := by
  intro x hx
  rw [← E.inner_starProjection_left_eq_right]
  apply hv
  obtain ⟨hxU, hxV⟩ := (joint_mem U V x).mp hx
  rw [joint_mem, ← hU, ← hV, hxU, hxV]
  exact ⟨rfl, rfl⟩

variable [CompleteSpace H]

theorem shear_orth (U V W : Iso) (hUV : Commute U V) (n : ℕ) (hn : n = 4 ∨ n = 8)
    (hu : ∀ x, U (W x) = W (U ((V ^ n) x))) (hv : ∀ x, V (W x) = W (V x))
    {e : H} (he : e ∈ sector U V) (hel : e ∈ low V) (hej : e ∈ (joint U V)ᗮ) :
    ⟪e, W e⟫_ℂ = 0 := by
  let E := sector U V
  let P := E.starProjection
  have hP := sector_projection U V
  obtain ⟨hTU, hTV⟩ := twist_commutes U V W P n hu hv
    (hP U (Commute.refl _) hUV) (hP V hUV.symm (Commute.refl _))
  let x := twist W P e
  have hx : x ∈ sector U V := sector_maps U V _ hTU hTV he
  have hxL : x ∈ low V := low_maps V _ hTV hel
  have heq : W x = P (W e) := twist_apply W P e
  have hwx : W x ∈ sector U V := heq.symm ▸ E.starProjection_apply_mem _
  have hl := disp_high_powers V (low V) x hxL
    (fun y hy => (low_equiv V V (Commute.refl _) y).mpr hy)
    (fun _ hy => low_bound V hy) n hn
  have h1 := sector_bound U V hwx
  rw [hu, hv, ← map_sub, ← map_sub, W.norm_map, W.norm_map] at h1
  have h2 := norm_sub_le_norm_sub_add_norm_sub (U ((V ^ n) x)) x (U x)
  rw [← map_sub, U.norm_map, norm_sub_rev x (U x)] at h2
  have h3 := sector_bound U V hx
  have hvx : V x = x := sub_eq_zero.mp (norm_eq_zero.mp
    (by linarith only [hl, h1, h2, h3, norm_nonneg (V x - x)] : ‖V x - x‖ = 0))
  have hux : U x = x := by
    rw [hvx, sub_self, norm_zero] at h3
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)
  have hj : W x ∈ joint U V := (joint_shear U V W n hu hv _).mpr
    ((joint_mem U V x).mpr ⟨hux, hvx⟩)
  calc
    _ = ⟪P e, W e⟫_ℂ := by rw [show P e = e from Submodule.starProjection_eq_self_iff.mpr he]
    _ = ⟪e, P (W e)⟫_ℂ := E.inner_starProjection_left_eq_right _ _
    _ = 0 := by
      rw [← heq]
      exact (Submodule.mem_orthogonal' _ _).mp hej _ hj


/-- One orientation of the comparison. The bound does not require a swap. -/
theorem oriented (U V W : Iso) (hUV : Commute U V)
    (hu : ∀ x, U (W x) = W (U ((V ^ 4) x))) (hv : ∀ x, V (W x) = W (V x))
    (v : H) (ε : ℝ) (hW : ‖W v - v‖ ≤ ε) (hV : ‖V v - v‖ ≤ ε)
    (hj : v ∈ (joint U V)ᗮ) :
    ‖(sector U V).starProjection v‖ ≤ 3/5 * ‖v‖ + 9 * ε := by
  let E := sector U V
  let L := low V
  let w := E.starProjection v
  let e := L.starProjection w
  have hPU := sector_projection U V U (Commute.refl _) hUV
  have hPV := sector_projection U V V hUV.symm (Commute.refl _)
  have hQU := low_projection V U hUV
  have hQV := low_projection V V (Commute.refl _)
  have hw : w ∈ E := E.starProjection_apply_mem _
  have he : e ∈ E := sector_maps U V L.starProjection hQU hQV hw
  have hel : e ∈ L := L.starProjection_apply_mem _
  have hej : e ∈ (joint U V)ᗮ :=
    proj_joint_orth U V L hQU hQV (proj_joint_orth U V E hPU hPV hj)
  have hve : RCLike.re ⟪v,e⟫_ℂ = ‖e‖ ^ 2 := by
    have h1 := Submodule.starProjection_inner_eq_zero v _ he
    have h2 := Submodule.starProjection_inner_eq_zero w _ hel
    rw [inner_sub_left, sub_eq_zero] at h1 h2
    exact (congrArg RCLike.re (h1.trans h2)).trans (inner_self_eq_norm_sq _)
  obtain ⟨h2u, h2v⟩ := square_shear U V W hu hv
  have hsize := estimate_three v e W ε hve hW
    (shear_orth U V W hUV 4 (.inl rfl) hu hv he hel hej)
    (shear_orth U V (W ^ 2) hUV 8 (.inr rfl) h2u h2v he hel hej)
  have herr : ‖V (w - e) - (w - e)‖ ≤ ε :=
    (residual_disp L V hQV w).trans ((projected_disp E V hPV v).trans hV)
  have hdiff : w - e ∈ Lᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hdist := high_bound V hdiff
  change ‖w‖ ≤ _
  linarith only [hsize, herr, hdist, norm_le_norm_sub_add w e]

end OrderT.Rel

