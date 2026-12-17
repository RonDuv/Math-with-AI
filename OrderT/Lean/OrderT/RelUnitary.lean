import Problem
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Elementary displacement bounds and the three orthogonal translates estimate. -/

set_option autoImplicit false

noncomputable section
namespace OrderT.Rel
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "Iso" => H ≃ₗᵢ[ℂ] H

theorem mul_apply (T S : Iso) (x : H) : (T * S) x = T (S x) := rfl

theorem sq_apply (T : Iso) (x : H) : (T ^ 2) x = T (T x) := by
  rw [pow_two, mul_apply]

theorem inv_apply (T : Iso) (x : H) : T⁻¹ (T x) = x := T.symm_apply_apply x

theorem apply_inv (T : Iso) (x : H) : T (T⁻¹ x) = x := T.apply_symm_apply x

theorem disp_sq_le (T : Iso) (x : H) : ‖(T ^ 2) x - x‖ ≤ 2 * ‖T x - x‖ := by
  rw [sq_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T x) _).trans ?_
  rw [← map_sub, T.norm_map, two_mul]

/-- A quadratic error estimate for doubling a power of an isometry. -/
theorem disp_sq_ge (T : Iso) (x : H) :
    2 * ‖T x - x‖ ≤ ‖(T ^ 2) x - x‖ + ‖T (T x - x) - (T x - x)‖ := by
  have hid : (T x - x) + (T x - x) =
      ((T ^ 2) x - x) - (T (T x - x) - (T x - x)) := by
    rw [map_sub, sq_apply]
    abel
  rw [← Complex.norm_ofNat 2, ← norm_smul, two_smul, hid]
  exact norm_sub_le _ _

/-- On a subspace preserved by T and with displacements at most 1/8,
the fourth and eighth powers have displacement at least three times the original. -/
theorem disp_high_powers (T : Iso) (L : Submodule ℂ H) (x : H) (hx : x ∈ L)
    (hTL : ∀ y ∈ L, T y ∈ L)
    (hL : ∀ y ∈ L, ‖T y - y‖ ≤ 1/8 * ‖y‖)
    (n : ℕ) (hn : n = 4 ∨ n = 8) :
    3 * ‖T x - x‖ ≤ ‖(T ^ n) x - x‖ := by
  have hT2L : ∀ y ∈ L, (T ^ 2) y ∈ L := by
    intro y hy
    rw [sq_apply]
    exact hTL _ (hTL _ hy)
  have h2 : ∀ y ∈ L, ‖(T ^ 2) y - y‖ ≤ 1/4 * ‖y‖ := by
    intro y hy
    linarith only [disp_sq_le T y, hL y hy]
  have h4 : ∀ y ∈ L, ‖(T ^ 4) y - y‖ ≤ 1/2 * ‖y‖ := by
    intro y hy
    have h := disp_sq_le (T ^ 2) y
    rw [← pow_mul] at h
    change ‖(T ^ 4) y - y‖ ≤ _ at h
    linarith only [h, h2 y hy]
  have hx1 := L.sub_mem (hTL _ hx) hx
  have hx2 := L.sub_mem (hT2L _ hx) hx
  have hx4 : (T ^ 4) x - x ∈ L := by
    apply L.sub_mem _ hx
    change (T ^ (2 * 2)) x ∈ L
    rw [pow_mul, sq_apply]
    exact hT2L _ (hT2L _ hx)
  have hy2 := disp_sq_ge T x
  have hy4 := disp_sq_ge (T ^ 2) x
  have hy8 := disp_sq_ge (T ^ 4) x
  rw [← pow_mul, show 2 * 2 = (4 : ℕ) by rfl] at hy4
  rw [← pow_mul, show 4 * 2 = (8 : ℕ) by rfl] at hy8
  rcases hn with rfl | rfl
  · linarith only [hy2, hy4, hL _ hx1, h2 _ hx2, norm_nonneg (T x - x)]
  · linarith only [hy2, hy4, hy8, hL _ hx1, h2 _ hx2, h4 _ hx4, norm_nonneg (T x - x)]

/-- The quadratic identity for orthogonal vectors, specialized to complex Hilbert space. -/
theorem norm_add_sq_of_orth {x y : H} (h : ⟪x, y⟫_ℂ = 0) :
    ‖x+y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), h, map_zero, mul_zero, add_zero]

theorem estimate_inner (v e : H) (S : Iso)
    (hve : RCLike.re ⟪v,e⟫_ℂ = ‖e‖ ^ 2) (d : ℝ) (hS : ‖S v - v‖ ≤ d) :
    ‖e‖ ^ 2 - d * ‖e‖ ≤ RCLike.re ⟪v, S e⟫_ℂ := by
  have he : RCLike.re ⟪S v - v, S e⟫_ℂ ≤ d * ‖e‖ := by
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [S.norm_map]
    exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)
  rw [inner_sub_left, map_sub, S.inner_map_map, hve] at he
  linarith only [he]

/-- Three orthogonal translates of a component of an almost invariant vector
each account for at most slightly more than a third of its squared norm. -/
theorem estimate_three (v e : H) (W : Iso) (ε : ℝ)
    (hve : RCLike.re ⟪v,e⟫_ℂ = ‖e‖ ^ 2)
    (hW : ‖W v - v‖ ≤ ε)
    (he1 : ⟪e, W e⟫_ℂ = 0) (he2 : ⟪e, (W ^ 2) e⟫_ℂ = 0) :
    ‖e‖ ≤ 3/5 * ‖v‖ + ε := by
  have ho : ⟪e + W e, (W ^ 2) e⟫_ℂ = 0 := by
    rw [inner_add_left, he2, sq_apply, W.inner_map_map, he1, add_zero]
  have hz : ‖e + W e + (W ^ 2) e‖ ≤ 9/5 * ‖e‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_add_sq_of_orth ho, norm_add_sq_of_orth he1,
      W.norm_map, (W ^ 2).norm_map]
    nlinarith only [sq_nonneg ‖e‖]
  have hW₂ : ‖(W ^ 2) v - v‖ ≤ 2 * ε :=
    (disp_sq_le W v).trans (mul_le_mul_of_nonneg_left hW (by norm_num))
  have hsum : RCLike.re ⟪v, e + W e + (W ^ 2) e⟫_ℂ ≤ ‖v‖ * (9/5 * ‖e‖) :=
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  rw [inner_add_right, inner_add_right, map_add, map_add, hve] at hsum
  rcases (norm_nonneg e).eq_or_lt with he | he
  · linarith only [he, norm_nonneg v, (norm_nonneg _).trans hW]
  apply le_of_mul_le_mul_right _ he
  linarith only [hsum, estimate_inner v e W hve ε hW, estimate_inner v e (W ^ 2) hve _ hW₂]

end OrderT.Rel

