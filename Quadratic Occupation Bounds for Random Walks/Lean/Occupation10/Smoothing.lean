import Occupation10.Correlation

/-! A scale-sensitive smoothing estimate for finite nonnegative functions. -/
set_option autoImplicit false
open scoped Classical InnerProductSpace
noncomputable section
namespace Occupation10
variable {G : Type} [Group G] {S : Finset G}

def move (S : Finset G) : (G →₀ ℝ) →ₗ[ℝ] (G →₀ ℝ) where
  toFun f := (S.card : ℝ)⁻¹ • ∑ s ∈ S, rho s f
  map_add' u v := by simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply, ← Finset.smul_sum]
    rw [smul_comm]

theorem move_def (S : Finset G) (f : G →₀ ℝ) :
    move S f = (S.card : ℝ)⁻¹ • ∑ s ∈ S, rho s f := rfl

theorem move_sub (hS : Marks S) (f : G →₀ ℝ) :
    move S f - f = (S.card : ℝ)⁻¹ • ∑ s ∈ S, (rho s f - f) := by
  have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.1.card_pos.ne'
  rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ h, move_def]

theorem move_symmetric (hS : Marks S) (u v : G →₀ ℝ) :
    ⟪move S u, v⟫_ℝ = ⟪u, move S v⟫_ℝ := by
  rw [move_def, move_def, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_bij' (fun i _ => i⁻¹) (fun i _ => i⁻¹)
    hS.2.1 hS.2.1 (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
  intro i _
  rw [← (rho i).inner_map_map u (rho i⁻¹ v)]
  change _ = ⟪rho i u, (rho i * rho i⁻¹) v⟫_ℝ
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

theorem move_contract (hS : Marks S) (f : G →₀ ℝ) : ‖move S f‖ ≤ ‖f‖ := by
  have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.1.card_pos.ne'
  rw [move_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simp only [LinearIsometryEquiv.norm_map, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ h,
    le_refl]

theorem move_total (hS : Marks S) (f : G →₀ ℝ) : total (move S f) = total f := by
  have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.1.card_pos.ne'
  simp only [move_def, total_smul, total_sum, total_rho, Finset.sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ h]

theorem move_nn (S : Finset G) {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ move S f x := by
  rw [move_def, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => hf _)

theorem inner_move (S : Finset G) (u v : G →₀ ℝ) :
    ⟪u, move S v⟫_ℝ = avg S (fun s => ⟪u, rho s v⟫_ℝ) := by
  rw [move_def, real_inner_smul_right, inner_sum, avg, div_eq_inv_mul]

theorem energy_form (hS : Marks S) (f : G →₀ ℝ) :
    energy S f = 2 * (‖f‖^2 - ⟪f, move S f⟫_ℝ) := by
  simp only [energy, corr_disp, avg_mul, avg_sub, avg_const hS.1, corr, inner_move]

theorem energy_le_four (hS : Marks S) (f : G →₀ ℝ) :
    energy S f ≤ 4 * ‖f‖^2 := by
  have h := (abs_real_inner_le_norm f (move S f)).trans
    (mul_le_mul_of_nonneg_left (move_contract hS f) (norm_nonneg _))
  rw [energy_form hS]
  linarith only [(abs_le.mp h).1]

def relax (S : Finset G) (f : G →₀ ℝ) : G →₀ ℝ :=
  (1/2 : ℝ) • (f + move S f)

theorem relax_le (hS : Marks S) (f : G →₀ ℝ) :
    ‖relax S f‖ ≤ ‖f‖ := by
  rw [relax, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_add_le f (move S f), move_contract hS f]

theorem relax_total (hS : Marks S) (f : G →₀ ℝ) : total (relax S f) = total f := by
  rw [relax, total_smul, total_add, move_total hS]
  ring

theorem relax_nn (S : Finset G) {f : G →₀ ℝ} (hf : ∀ x, 0 ≤ f x) (x : G) :
    0 ≤ relax S f x := by
  rw [relax, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
  exact mul_nonneg (by norm_num) (add_nonneg (hf x) (move_nn S hf x))

theorem relax_displ (S : Finset G) (f : G →₀ ℝ) :
    relax S f = f + (1/2 : ℝ) • (move S f - f) := by
  ext i
  simp only [relax, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, smul_eq_mul]
  ring

theorem relax_lower (hS : Marks S) (f : G →₀ ℝ) :
    ‖f‖^2 - energy S f / 2 ≤ ‖relax S f‖^2 := by
  rw [relax_displ, norm_add_sq_real, real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, energy_form hS]
  linarith only [sq_nonneg ‖(1/2 : ℝ) • (move S f - f)‖]

theorem relax_energy (hS : Marks S) (f : G →₀ ℝ) :
    energy S (relax S f) ≤ energy S f - ‖move S f - f‖^2 := by
  let d := move S f - f
  have h := energy_le_four hS d
  rw [energy_form hS] at h
  have hd : ⟪d, move S f⟫_ℝ - ⟪d, f⟫_ℝ = ‖d‖^2 := by
    rw [← inner_sub_right]
    exact real_inner_self_eq_norm_sq d
  rw [relax_displ, energy_form hS, energy_form hS]
  change 2 * (‖f + (1/2 : ℝ) • d‖^2 -
    ⟪f + (1/2 : ℝ) • d, move S (f + (1/2 : ℝ) • d)⟫_ℝ) ≤ _ - ‖d‖^2
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), map_add, map_smul,
    inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, ← move_symmetric hS f d,
    real_inner_comm d (move S f), real_inner_comm d f]
  linarith only [hd, h]

theorem disp_bound (hS : Marks S) (T : Finset G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : G →₀ ℝ) (x : G), x ∈ T →
      ‖rho x f - f‖^2 ≤ C * energy S f := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun _ _ hx => by simp at hx⟩
  | @insert g U _ ih =>
    obtain ⟨w,hw,rfl⟩ := hS.2.2 g
    obtain ⟨C,hC,hh⟩ := ih
    refine ⟨max C ((w.length : ℝ)^2 * S.card), hC.trans (le_max_left ..), ?_⟩
    intro f x hx
    have h0 := energy_nonneg S f
    rcases Finset.mem_insert.mp hx with rfl|hx
    · have h := pow_le_pow_left₀ (norm_nonneg _) (word_displacement f w hw) 2
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) h0)
    · exact (hh f x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) h0)

theorem energy_floor [Infinite G] (hS : Marks S) (A : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : G →₀ ℝ, (∀ x, 0 ≤ u x) → total u = A →
      1/2 ≤ ‖u‖^2 → δ ≤ energy S u := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * A^2)
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq G n
  obtain ⟨C, hC, h⟩ := disp_bound hS T
  have hp : 0 < C := by linarith
  refine ⟨(1/2)/C, by positivity, ?_⟩
  intro u hu ht hnrm
  by_contra! hlow
  have hl := (lt_div_iff₀ hp).mp hlow
  have ht' : ∑ _x ∈ T, (1/4 : ℝ) ≤ ∑ x ∈ T, corr u x := by
    refine Finset.sum_le_sum fun x hx => ?_
    linarith only [corr_disp u x, h u x hx, hl, hnrm]
  have he := ht'.trans (sum_corr_le hu T)
  rw [Finset.sum_const, nsmul_eq_mul, hT, ht] at he
  linarith only [he, hn]

def defect (S : Finset G) (v : G →₀ ℝ) : ℝ := ‖move S v - v‖^2

/-- Smoothing with a small residual, relative to the geometric mean of the
input and output energies. No uniform bound on their ratio is needed. -/
theorem smooth_raw [Infinite G] (hS : Marks S) {f : G →₀ ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf1 : ‖f‖ = 1) :
    ∃ v : G →₀ ℝ, (∀ x, 0 ≤ v x) ∧ total v = total f ∧ 1/2 ≤ ‖v‖^2 ∧
      energy S v ≤ energy S f ∧ defect S v ≤ 2 * energy S f * energy S v := by
  have hne : f ≠ 0 := norm_pos_iff.mp (by rw [hf1]; norm_num)
  have he := energy_pos hS hne
  obtain ⟨δ, hδ, hd⟩ := energy_floor hS (total f)
  by_contra! hbad
  have all : ∀ n : ℕ, ∃ v : G →₀ ℝ, (∀ x, 0 ≤ v x) ∧ total v = total f ∧
      energy S v + 4 * energy S f * (1 - ‖v‖^2) ≤ energy S f ∧
      ‖v‖ ≤ 1 ∧ energy S v ≤ energy S f - n * (2 * energy S f * δ) := by
    intro n
    induction n with
    | zero => exact ⟨f, hf, rfl, by simp [hf1], le_of_eq hf1, by simp⟩
    | succ n ih =>
      obtain ⟨v, hv, ht, ha, hv1, hb⟩ := ih
      have hp := energy_nonneg S v
      have hv2 : ‖v‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hv1 2
      have hve : energy S v ≤ energy S f := by
        linarith only [ha, mul_nonneg he.le (sub_nonneg.mpr hv2)]
      have hvl : 1/2 ≤ ‖v‖^2 := by
        apply le_of_mul_le_mul_left _ he
        linarith only [ha, hp, he]
      have hl := hd v hv ht hvl
      have hfail := hbad v hv ht hvl hve
      unfold defect at hfail
      have hr := relax_energy hS v
      refine ⟨relax S v, relax_nn S hv, (relax_total hS v).trans ht, ?_,
        (relax_le hS v).trans hv1, ?_⟩
      · linarith only [hr, ha, hfail, mul_le_mul_of_nonneg_left (relax_lower hS v) he.le]
      · rw [Nat.cast_succ]
        linarith only [hr, hb, hfail, mul_le_mul_of_nonneg_left hl he.le]
  obtain ⟨n, hn⟩ := exists_nat_gt (energy S f / (2 * energy S f * δ))
  have hx := (div_lt_iff₀ (by positivity : 0 < 2 * energy S f * δ)).mp hn
  obtain ⟨v, _, _, _, _, hv⟩ := all n
  linarith only [energy_nonneg S v, hv, hx]

end Occupation10
