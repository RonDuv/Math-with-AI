import Tensor.Test
import RankTest.Words
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Selection of a rank test and repetition counts for one tensor level. -/
open LiouvilleProblem.RankTest Module
set_option autoImplicit false
noncomputable section

namespace LiouvilleProblem.Tensor

structure GoodTest (l D : ℕ) where
  t : Test
  k : ℕ
  j : ℕ
  pos_p : 0 < t.p
  pos_k : 0 < k
  pos_j : 0 < j
  many : 1 ≤ (k:ℝ) * t.p * (1 / (2^l : ℝ))
  indices : (t.L:ℝ)^2 ≤ (1 / (2^l : ℝ)) * j
  long : 10 ≤ (1 / (2^l : ℝ))^2 * t.L
  small : 8 * (D:ℝ) * k * (100 / (1 / (2^l : ℝ))^3) * t.r ≤
    (1 / (2^l : ℝ))^4 * t.L

private theorem rank_one_le (t : Test) : 1 ≤ t.r := by
  rw [Test.r, RankTest.rank, ← avg_const t.P t.normP t.L 1]
  apply avg_le t.P (fun a => (t.posP a).le)
  intro x
  have hu : Submodule.span F {t.v} ≤ columns (trajectory t.g t.v x) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span ⟨0, zero_trajectory t.g t.v x⟩)
  have hh := Submodule.finrank_mono hu
  rw [finrank_span_singleton t.v_ne] at hh
  exact_mod_cast hh

theorem hasGoodTest (sep : Separated) (l D : ℕ) (hl : 10 ≤ l) (hd : 0 < D) :
    Nonempty (GoodTest l D) := by
  let δ := 1 / (2^l : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1 := by
    have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hl
    exact (div_le_one (by positivity)).mpr (by norm_num at h; linarith)
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  let ε := δ^8 / (1600 * D)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨t,hp,hs⟩ := sep ε hε
  have hp1 : t.p ≤ 1 := (pivot_bounds t.Q t.g t.v (fun a => (t.posQ a).le) t.normQ t.L).2
  have hpd : 0 < t.p * δ := mul_pos hp hδ
  let k := ⌈1 / (t.p * δ)⌉₊
  have hlo : 1 ≤ (k:ℝ) * t.p * δ := by
    rw [mul_assoc, ← div_le_iff₀ hpd]
    exact Nat.le_ceil _
  have hhi : (k:ℝ) * t.p * δ ≤ 2 := by
    rw [mul_assoc]
    calc
      _ ≤ (1 / (t.p * δ) + 1) * (t.p * δ) :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hpd.le
      _ = 1 + t.p * δ := by rw [add_mul, div_mul_cancel₀ _ hpd.ne', one_mul]
      _ ≤ 2 := by linarith only [(mul_le_of_le_one_right hp.le hδ1).trans hp1]
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨j,hj⟩ := exists_nat_gt ((t.L:ℝ)^2 / δ)
  have hpj : 0 < j := by exact_mod_cast (lt_of_le_of_lt (by positivity) hj : (0:ℝ) < j)
  refine ⟨⟨t, k, j, hp, hk, hpj, hlo, ?_, ?_, ?_⟩⟩
  · rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hj).le
  · have hε' : ε ≤ δ^2 / 10 := by
      have h := pow_le_pow_of_le_one hδ.le hδ1 (by decide : 2 ≤ 8)
      exact (div_le_div₀ (by positivity) h (by norm_num) (by linarith only [hD]))
    have h : 1 ≤ δ^2 / 10 * t.L := (rank_one_le t).trans
      (hs.trans ((mul_le_of_le_one_right (by positivity) hp1).trans
        (mul_le_mul_of_nonneg_right hε' (by positivity))))
    linarith only [h]
  · change 8 * (D:ℝ) * k * (100 / δ^3) * t.r ≤ δ^4 * t.L
    calc
      _ ≤ 8 * (D:ℝ) * k * (100 / δ^3) * (ε * t.L * t.p) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (k * t.p * δ / 2) * (δ^4 * t.L) := by unfold ε; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by linarith only [hhi])

end LiouvilleProblem.Tensor
