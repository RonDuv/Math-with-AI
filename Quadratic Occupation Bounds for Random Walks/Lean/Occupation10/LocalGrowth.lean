import Occupation10.Fall
import Occupation10.Barrier
import Occupation10.Covariance

/-! Expansion for groups with no finite-index subgroup mapping onto the integers. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
noncomputable section
namespace Occupation10
variable {G : Type} [Group G] [Infinite G] {S : Finset G}

private theorem length_scale :
    ∃ L : ℕ, 2 ≤ L ∧ (10000000:ℝ) * 1000000^16 ≤ L := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max 2 ((10000000:ℝ) * 1000000^16))
  exact ⟨L, by exact_mod_cast (le_max_left _ _).trans hL.le, (le_max_right _ _).trans hL.le⟩

private theorem residual_small {d b e τ : ℝ} (hb : 0 < b) (he : 0 < e)
    (hdef : d * b^2 ≤ (1/1000:ℝ)^2 * e^2) (hle : e ≤ τ * b^2) :
    d ≤ τ * e := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
  linarith only [hdef, sq_nonneg e, mul_le_mul_of_nonneg_right hle he.le]

theorem nonindicable_dilation (hS : Marks S) (hn : ¬ Indicable G) : Dilation S := by
  obtain ⟨m, hm, τ, hτ, hvar⟩ := covariance S hS hn rho
  obtain ⟨L, hL, hlarge⟩ := length_scale
  have hLr : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0:ℝ) < L := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0:ℝ) < m := one_pos.trans_le hm1
  have hs1 : (1:ℝ) ≤ S.card := by exact_mod_cast hS.1.card_pos
  let R := (m:ℝ)^2 * (S.card : ℝ)
  have hsR : (S.card : ℝ) ≤ R :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm1)
  have hR1 : 1 ≤ R := hs1.trans hsR
  have hR : 0 < R := one_pos.trans_le hR1
  let δ := min τ (1 / (R^2 * (L:ℝ)^2 * 10000000^2))
  have hδ : 0 < δ := lt_min hτ (by positivity)
  refine ⟨L, 1/1000, δ, hL, by norm_num, by norm_num, hδ, ?_⟩
  intro v b hv hb hb1 he heδ hdef
  let t := b / L
  have ht : 0 < t := by unfold t; positivity
  have htb : t ≤ b/2 := div_le_div_of_nonneg_left hb.le (by norm_num) hLr
  have htb' : t ≤ b := by linarith
  have hsml : R^2 * energy S v ≤ t^2 / 10000000^2 := by
    have h := heδ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg b))
    apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg R))
    unfold t
    exact le_of_eq (by field_simp)
  have hshort : R * energy S v ≤ t^2 / 10000000^2 :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hR1 (by decide : (2:ℕ) ≠ 0)) he.le).trans hsml
  have hgen (s : G) (hs : s ∈ S) : ‖rho s v - v‖ ≤ b / 10000000 := by
    apply (generator_displacement v hs).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow]
    exact ((mul_le_mul_of_nonneg_right hsR he.le).trans hshort).trans (by gcongr)
  have hvar' : BlockVariance S m v := by
    intro w
    apply hvar v w he
    rw [← move_sub hS]
    exact residual_small hb he hdef
      (heδ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  have hfar (d : ℝ) (hd : b / 10000000 ≤ d) : weight t (d^2) ≤ 1 / 1000000 := by
    apply weight_far ht (by norm_num)
    refine le_trans ?_ hd
    unfold t
    rw [← mul_div_assoc, div_le_div_iff₀ hLp (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hlarge hb.le]
  have hmean (x : G) (hx : ‖rho x v - v‖ ≤ b) :
      block S m (fun z => ‖rho (x*z) v - v‖^2) ≤ ‖rho x v - v‖^2 + 2 * (m * energy S v) := by
    have hstep : ((m:ℝ)^2 * S.card) * energy S v ≤ b^2 :=
      hshort.trans (by linarith only [pow_le_pow_left₀ ht.le htb' 2, sq_nonneg b])
    have h := (block_drift hS hb hdef hstep x (by linarith)).2
    unfold delta at h
    rw [(Cov.mean_block hS m).sub, (Cov.mean_block hS m).const] at h
    linarith only [h]
  have hfall := block_fall hS hm he hvar' hb ht htb hdef
    (hshort.trans (by linarith only [sq_nonneg t]))
    (hsml.trans (by linarith only [sq_nonneg t]))
  have h := barrier_growth hS m v hv b t _ hb (by linarith) ht htb (mul_pos hmp he)
    hgen (weight t) (fun _ => weight_bounds ht) hfar hmean hfall
  have heq : b/t = (L:ℝ) := by unfold t; field_simp
  rwa [heq] at h

end Occupation10
