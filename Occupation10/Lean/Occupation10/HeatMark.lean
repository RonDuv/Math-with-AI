import Occupation10.HeatOp

/-! Comparison of the marked energy with arbitrary finite restrictions containing fixed words. -/
set_option autoImplicit false
open scoped Classical ENNReal InnerProductSpace Pointwise
noncomputable section

namespace Occupation10.Heat
variable {G : Type} [Group G] {μ : G → ℝ≥0∞} {ℓ : G → ℕ} {S : Finset G}

/-- Only this side of the exact word-length specification is used in the upper bound. -/
def Represents (S : Finset G) (ℓ : G → ℕ) : Prop :=
  ∀ x : G, ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = x ∧ w.length = ℓ x

theorem marking (hw : WordLength ℓ) :
    ∃ S : Finset G, Marks S ∧ 1 ∈ S ∧ Represents S ℓ := by
  obtain ⟨A, hA, h⟩ := hw
  have hrep : Represents (insert 1 A) ℓ := by
    intro x
    obtain ⟨w, hm, hprod, hlen⟩ := (h x).1
    exact ⟨w, fun a ha => Finset.mem_insert_of_mem (hm a ha), hprod, hlen⟩
  refine ⟨insert 1 A, ⟨Finset.insert_nonempty _ _, ?_, ?_⟩, Finset.mem_insert_self .., hrep⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · simp
    · exact Finset.mem_insert_of_mem (hA s hs)
  · intro x
    obtain ⟨w, hw, hprod, _⟩ := hrep x
    exact ⟨w, hw, hprod⟩

theorem padded {r : ℕ} (h1 : (1 : G) ∈ S) (hrep : Represents S ℓ)
    {x : G} (hx : ℓ x ≤ r) : x ∈ S ^ r := by
  obtain ⟨w, hw, rfl, hlen⟩ := hrep x
  have hw' : w.prod ∈ S ^ w.length := by
    clear hlen hx
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Finset.mul_mem_mul (hw _ (List.mem_cons_self ..))
        (ih (fun s hs => hw _ (List.mem_cons_of_mem _ hs)))
  have hle : w.length ≤ r := hlen ▸ hx
  apply (show S ^ w.length ⊆ S ^ r from ?_) hw'
  exact Finset.pow_subset_pow_right h1 hle

theorem scaled_energy (T : Finset G) (v : G →₀ ℝ) :
    T.card * energy T v = ∑ s ∈ T, ‖rho s v - v‖^2 := by
  by_cases hT : T.Nonempty
  · have hc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    rw [energy, avg, mul_div_cancel₀ _ hc.ne']
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

theorem compare_support (hl : Law μ) (T : Finset G) (hT : ∀ s ∈ T, 0 < μ s) :
    ∃ A : ℝ, 0 < A ∧ ∀ F : Finset G, T ⊆ F → ∀ v : G →₀ ℝ,
      T.card * energy T v ≤ A * (‖v‖^2 - ‖P μ F v‖^2) := by
  let W := 1 + ∑ s ∈ T, (μ s).toReal⁻¹
  have hw : 0 < W := by dsimp [W]; positivity
  refine ⟨W * 4, by positivity, ?_⟩
  intro F hF v
  rw [scaled_energy, mul_assoc]
  calc
    _ ≤ W * ∑ s ∈ T, (μ s).toReal * ‖rho s v - v‖^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have hp := ENNReal.toReal_pos (hT s hs).ne' (wt_finite hl s)
      have hinv : (μ s).toReal⁻¹ ≤ W :=
        (Finset.single_le_sum (f := fun t => (μ t).toReal⁻¹)
          (fun _ _ => by positivity) hs).trans (le_add_of_nonneg_left zero_le_one)
      calc
        _ = (μ s).toReal⁻¹ * ((μ s).toReal * ‖rho s v - v‖^2) :=
          (inv_mul_cancel_left₀ hp.ne' _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hinv (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => by positivity)).trans
        (weighted_drop hl F v)) hw.le

/-- Every generator of the marking has a fixed positive-support spelling.
Thus the comparison is uniform in the larger finite restriction. -/
theorem compare_mark (hl : Law μ) (hm : Marks S) :
    ∃ T : Finset G, ∃ c : ℝ, 0 < c ∧ ∀ F : Finset G, T ⊆ F → ∀ v : G →₀ ℝ,
      c * energy S v ≤ ‖v‖^2 - ‖P μ F v‖^2 := by
  have ha : ∀ x : G, ∃ w : List G, (∀ a ∈ w, 0 < μ a) ∧ w.prod = x := hl.2.2
  choose w hw hp using ha
  let T := S.biUnion fun s => (w s).toFinset
  have ht : ∀ a ∈ T, 0 < μ a := by
    intro a h
    obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp h
    exact hw s a (List.mem_toFinset.mp hs)
  obtain ⟨A, hA, hcomp⟩ := compare_support hl T ht
  let L := 1 + ∑ s ∈ S, ((w s).length : ℝ)^2
  have hL : 0 < L := by dsimp [L]; positivity
  have hc : 0 < L * A := by positivity
  refine ⟨T, (L * A)⁻¹, inv_pos.mpr hc, ?_⟩
  intro F hF v
  rw [inv_mul_le_iff₀ hc, mul_assoc]
  calc
    _ ≤ L * (T.card * energy T v) := by
      rw [energy, ← avg_const hm.1 (L * _)]
      refine avg_mono fun s hs => ?_
      have hw' : ∀ a ∈ w s, a ∈ T := fun a h =>
        Finset.mem_biUnion.mpr ⟨s, hs, List.mem_toFinset.mpr h⟩
      have hwd := word_displacement v (w s) hw'
      rw [hp] at hwd
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hwd 2
      have hne := mul_nonneg (Nat.cast_nonneg T.card : (0:ℝ) ≤ _) (energy_nonneg T v)
      rw [mul_pow, Real.sq_sqrt hne] at hsq
      refine hsq.trans (mul_le_mul_of_nonneg_right ?_ hne)
      exact (Finset.single_le_sum (f := fun a => ((w a).length : ℝ)^2)
        (fun _ _ => sq_nonneg _) hs).trans (le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcomp F hF v) hL.le

theorem overlap_lower (hrep : Represents S ℓ) {r : ℕ} {t : ℝ}
    (ht : (r : ℝ)^2 * S.card * t ≤ 1)
    {f : G →₀ ℝ} (he : energy S f ≤ t * ‖f‖^2) {x : G} (hx : ℓ x ≤ r) :
    ‖f‖^2 / 2 ≤ ⟪f, rho x f⟫_ℝ := by
  obtain ⟨w, hw, hp, hlen⟩ := hrep x
  have hd := word_displacement f w hw
  rw [hp, hlen] at hd
  have hne := mul_nonneg (Nat.cast_nonneg S.card : (0:ℝ) ≤ _) (energy_nonneg S f)
  have hdisp : ‖rho x f - f‖^2 ≤ ‖f‖^2 := by
    calc
      _ ≤ ((r : ℝ) * Real.sqrt (S.card * energy S f))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hd.trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (Real.sqrt_nonneg _))) _
      _ = (r : ℝ)^2 * S.card * energy S f := by rw [mul_pow, Real.sq_sqrt hne, mul_assoc]
      _ ≤ (r : ℝ)^2 * S.card * (t * ‖f‖^2) := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (sq_nonneg _) ht
  rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, real_inner_comm] at hdisp
  linarith

end Occupation10.Heat
