import Occupation10.HeatOp

/-! Transfer from the lazy finite operator to the prescribed time and occupation convention. -/
set_option autoImplicit false
open scoped Classical ENNReal InnerProductSpace
noncomputable section

namespace Occupation10.Heat
variable {G : Type} [Group G] {μ : G → ℝ≥0∞} {F : Finset G} {f g : G →₀ ℝ}

theorem overlap_sum (hl : Law μ) (F : Finset G) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (n : ℕ) :
    (∑' x, mass (cut μ F) n x * ENNReal.ofReal ⟪f, rho x g⟫_ℝ) =
      ENNReal.ofReal ⟪f, (Q μ F)^[n] g⟫_ℝ := by
  induction n generalizing g with
  | zero =>
    rw [tsum_eq_single 1]
    · simp only [mass, ite_true, one_mul, map_one, Function.iterate_zero_apply]
      rfl
    · intro x hx
      simp [mass, hx]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih (Q_pos hg)]
    simp only [mass, step, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    calc
      _ = ∑' s, ∑' x, mass (cut μ F) n x * cut μ F s * ENNReal.ofReal ⟪f, rho (x*s) g⟫_ℝ := by
        refine tsum_congr fun s => ?_
        rw [← (Equiv.mulRight s).tsum_eq]
        simp only [Equiv.coe_mulRight, mul_inv_cancel_right]
      _ = _ := by
        rw [tsum_comm]
        refine tsum_congr fun x => ?_
        rw [tsum_eq_sum (s := F) (by intro s hs; simp [cut, hs])]
        simp only [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp only [Q, map_sum, map_smul, inner_sum, real_inner_smul_right]
        rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg ENNReal.toReal_nonneg
          (inner_pos hf (fun y => hg ((y * x) * s))))]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [cut, ite_eq_left hs, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (wt_finite hl s), map_mul]
        rfl

/-- Moving one ordinary step between a lazy sequence and its initial value. -/
theorem row_step (hl : Law μ) (hF : ∀ s ∈ F, s⁻¹ ∈ F)
    (hs : Summable (fun n => ⟪(P μ F)^[n] f,g⟫_ℝ)) :
    Summable (fun n => ⟪(P μ F)^[n] f,Q μ F g⟫_ℝ) ∧
      (∑' n, ⟪(P μ F)^[n] f,Q μ F g⟫_ℝ) + 2 * ⟪f,g⟫_ℝ =
      ∑' n, ⟪(P μ F)^[n] f,g⟫_ℝ := by
  let a (n : ℕ) := ⟪(P μ F)^[n] f,g⟫_ℝ
  have ht : Summable (fun n => a (n+1)) := (summable_nat_add_iff 1).mpr hs
  have he : (fun n => ⟪(P μ F)^[n] f,Q μ F g⟫_ℝ) =
      (fun n => 2 * a (n+1) - a n) := by
    ext n
    dsimp only [a]
    rw [Function.iterate_succ_apply', P_adj hl hF, P, real_inner_smul_right, inner_add_right]
    ring
  refine ⟨he.symm ▸ ((ht.mul_left 2).sub hs), ?_⟩
  rw [he, (ht.mul_left 2).tsum_sub hs, ht.tsum_mul_left]
  have hz : (∑' n, a n) = ⟪f,g⟫_ℝ + ∑' n, a (n+1) := hs.tsum_eq_zero_add
  change 2 * (∑' n, a (n+1)) - (∑' n, a n) + 2 * ⟪f,g⟫_ℝ = ∑' n, a n
  linarith

theorem ordinary_prefix (hl : Law μ) (hF : ∀ s ∈ F, s⁻¹ ∈ F)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hs : Summable (fun n => ⟪(P μ F)^[n] f,g⟫_ℝ)) (N : ℕ) :
    2 * (∑ j ∈ Finset.range N, ⟪f,(Q μ F)^[j] g⟫_ℝ) ≤
      ∑' n, ⟪(P μ F)^[n] f,g⟫_ℝ := by
  induction N generalizing g with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact tsum_nonneg fun n => inner_pos (Pn_pos hf n) hg
  | succ N ih =>
    obtain ⟨hs', he⟩ := row_step hl hF hs
    rw [Finset.sum_range_succ', mul_add, ← he]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact add_le_add (ih (Q_pos hg) hs') le_rfl

/-- A summable lazy correlation controls every ordinary visit, including the initial one. -/
theorem by_overlap (hl : Law μ) (hF : ∀ s ∈ F, s⁻¹ ∈ F)
    {ℓ : G → ℕ} {r : ℕ} {B b : ℝ} (hB : 0 < B)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hov : ∀ x, ℓ x ≤ r → B ≤ ⟪f,rho x g⟫_ℝ)
    (hs : Summable (fun n => ⟪(P μ F)^[n] f,g⟫_ℝ))
    (hb : (∑' n, ⟪(P μ F)^[n] f,g⟫_ℝ) ≤ 2 * (B * b)) :
    occupation ℓ (cut μ F) r ≤ ENNReal.ofReal b := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hB).ne'
    ENNReal.ofReal_ne_top).mp
  rw [Finset.mul_sum, ← ENNReal.ofReal_mul hB.le]
  calc
    _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal ⟪f,(Q μ F)^[j] g⟫_ℝ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← overlap_sum hl F hf hg, ← ENNReal.tsum_mul_left]
      apply tsum_le_tsum
      intro x
      by_cases hx : ℓ x ≤ r
      · simp only [ite_eq_left hx]
        rw [mul_comm]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hov x hx)) _
      · simp [hx]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => inner_pos hf (Qn_pos hg j))]
      exact ENNReal.ofReal_le_ofReal (by linarith [ordinary_prefix hl hF hf hg hs N])

end Occupation10.Heat
