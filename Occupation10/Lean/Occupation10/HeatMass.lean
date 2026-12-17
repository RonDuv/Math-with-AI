import Occupation10.Basic

/-! Green functions on small balls and monotone finite restrictions of the step law. -/
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
noncomputable section

namespace Occupation10.Heat
variable {G : Type} [Group G] {μ : G → ℝ≥0∞} {ℓ : G → ℕ}

/-- Induction on the time cutoff avoids any finiteness assumption on the Green sum. -/
theorem green_le (hl : Law μ) (x : G) :
    ∑' n, mass μ n x ≤ ∑' n, mass μ n 1 := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    by_cases hx : x = 1
    · exact hx ▸ sum_le_tsum _
    rw [Finset.sum_range_succ']
    simp only [mass, hx, ite_false, add_zero, step]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    calc
      _ ≤ ∑' s, (∑' n, mass μ n 1) * μ s := by
        apply tsum_le_tsum
        intro s
        dsimp only
        rw [← Finset.sum_mul]
        exact mul_le_mul_left (ih _) _
      _ = _ := by rw [ENNReal.tsum_mul_left, hl.1, mul_one]

theorem small_case (hl : Law μ) (ht : Transient μ) (hs : SmallBalls ℓ) : Quadratic ℓ μ := by
  obtain ⟨C, hC⟩ := hs
  refine ⟨C * ∑' n, mass μ n 1, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ht, ?_⟩
  intro r hr
  obtain ⟨B, hB, hcard⟩ := hC r hr
  unfold occupation
  rw [tsum_comm, tsum_eq_sum (s := B) (by
    intro x hx
    simp [show ¬ℓ x ≤ r from fun h => hx (hB _ h)])]
  calc
    _ ≤ ∑ _ ∈ B, ∑' n, mass μ n 1 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : ℓ x ≤ r
      · simpa [hx] using green_le hl x
      · simp [hx]
    _ = B.card * ∑' n, mass μ n 1 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * (r : ℝ≥0∞)^2) * ∑' n, mass μ n 1 := by
      gcongr
      exact_mod_cast hcard
    _ = _ := by ac_rfl

def cut (μ : G → ℝ≥0∞) (F : Finset G) (x : G) : ℝ≥0∞ :=
  if x ∈ F then μ x else 0

omit [Group G] in
theorem cut_mono (μ : G → ℝ≥0∞) {A B : Finset G} (h : A ⊆ B) :
    cut μ A ≤ cut μ B := by
  intro x
  by_cases hx : x ∈ A
  · simp [cut, hx, h hx]
  · simp [cut, hx]

theorem mass_mono {ν : G → ℝ≥0∞} (h : μ ≤ ν) (n : ℕ) :
    mass μ n ≤ mass ν n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro x
    simp only [mass, step]
    apply tsum_le_tsum
    intro s
    exact mul_le_mul' (ih _) (h _)

/-- Monotone convergence for a net indexed by finite subsets. -/
theorem tsum_iSup_le {A B : Type} (f : A → Finset B → ℝ≥0∞) (hm : ∀ a, Monotone (f a)) :
    (∑' a, ⨆ F, f a F) ≤ ⨆ F, ∑' a, f a F := by
  have hs (s : Finset A) : (∑ a ∈ s, ⨆ F, f a F) ≤ ⨆ F, ∑ a ∈ s, f a F := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine (add_le_add le_rfl ih).trans ?_
      rw [ENNReal.iSup_add]
      apply iSup_le
      intro I
      rw [ENNReal.add_iSup]
      apply iSup_le
      intro J
      refine le_iSup_of_le (I ∪ J) (add_le_add (hm a Finset.subset_union_left) ?_)
      exact Finset.sum_le_sum fun x _ => hm x Finset.subset_union_right
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s => (hs s).trans (iSup_mono fun _ => sum_le_tsum _)

theorem mass_cut_sup (μ : G → ℝ≥0∞) (n : ℕ) (x : G) :
    mass μ n x ≤ ⨆ F : Finset G, mass (cut μ F) n x := by
  induction n generalizing x with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass, step]
    refine le_trans ?_ (tsum_iSup_le
      (fun s F => mass (cut μ F) n (x * s⁻¹) * cut μ F s)
      (fun _ _ _ h => mul_le_mul' (mass_mono (cut_mono μ h) n _) (cut_mono μ h _)))
    apply tsum_le_tsum
    intro s
    refine (mul_le_mul_left (ih (x * s⁻¹)) (μ s)).trans ?_
    rw [ENNReal.iSup_mul]
    apply iSup_le
    intro F
    refine le_iSup_of_le (insert s F) ?_
    rw [show cut μ (insert s F) s = μ s by simp [cut]]
    exact mul_le_mul_left (mass_mono (cut_mono μ (Finset.subset_insert _ _)) n _) _

theorem lift_cut (μ : G → ℝ≥0∞) (ℓ : G → ℕ) (r : ℕ) (T : Finset G) {b : ℝ≥0∞}
    (h : ∀ F : Finset G, T ⊆ F → (∀ s ∈ F, s⁻¹ ∈ F) → occupation ℓ (cut μ F) r ≤ b) :
    occupation ℓ μ r ≤ b := by
  let p (n : ℕ) (x : G) (F : Finset G) :=
    if ℓ x ≤ r then mass (cut μ F) n x else 0
  have hp (n : ℕ) (x : G) : Monotone (p n x) := by
    intro A B hAB
    by_cases hx : ℓ x ≤ r
    · simpa only [p, ite_eq_left hx] using mass_mono (cut_mono μ hAB) n x
    · simp [p, hx]
  have hmono (n : ℕ) : Monotone (fun F => ∑' x, p n x F) :=
    fun _ _ hab => tsum_le_tsum fun x => hp n x hab
  calc
    occupation ℓ μ r ≤ ∑' n, ⨆ F, ∑' x, p n x F := by
      apply tsum_le_tsum
      intro n
      refine le_trans ?_ (tsum_iSup_le (p n) (hp n))
      apply tsum_le_tsum
      intro x
      by_cases hx : ℓ x ≤ r
      · simpa only [p, ite_eq_left hx] using mass_cut_sup μ n x
      · simp [p, hx]
    _ ≤ ⨆ F, ∑' n, ∑' x, p n x F := tsum_iSup_le _ hmono
    _ ≤ b := by
      apply iSup_le
      intro F
      let A := F ∪ T
      let B := A ∪ A⁻¹
      have hT : T ⊆ B := Finset.subset_union_right.trans Finset.subset_union_left
      have hF : F ⊆ B := Finset.subset_union_left.trans Finset.subset_union_left
      have hB : ∀ s ∈ B, s⁻¹ ∈ B := by
        intro s hs
        simp only [B, Finset.mem_union, Finset.mem_inv', inv_inv] at hs ⊢
        exact hs.symm
      exact (tsum_le_tsum fun n => hmono n hF).trans (h B hT hB)

end Occupation10.Heat
